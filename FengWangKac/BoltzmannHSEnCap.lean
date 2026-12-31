import FengWangKac.BoltzmannHSEnProject

/-! # Velocity costs for the inner and outer caps -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

open Two (flux_cont flux_zero flux_integral target_int target_nonneg)
def charge (f : Velocity → ℝ) (S : Shell) (Z v₀ : Velocity) (s t δ : ℝ) (e : Direction) :=
  payment f S Z t δ e + cost f S v₀ s (t*δ^2) e

theorem small_nonneg (hf : PositiveDensity f) (S : Shell) (v₀ : Velocity) (ht : 0 < t) (hd : 0 < δ)
    (e : Direction) : 0 ≤ cost f S v₀ s (t*δ^2) e := by
  unfold cost
  apply indicator_nonneg
  exact fun e _ => mul_nonneg (product_pos hf _).le (by positivity)

theorem charge_nonneg (hf : PositiveDensity f) (S : Shell) (Z v₀ : Velocity) (ht : 0 < t) (hd : 0 < δ)
    (e : Direction) : 0 ≤ charge f S Z v₀ s t δ e :=
  add_nonneg (payment_nonneg hf _ _ _ _ _) (small_nonneg hf _ _ ht hd _)

theorem charge_int (hf : LogSlice f c C a A L) (S : Shell) (Z v₀ : Velocity) (s t δ : ℝ) :
    Integrable (charge f S Z v₀ s t δ) surface := by
  have hs : Integrable (cost f S v₀ s (t*δ^2)) surface :=
    (compact_int ((likelihood_cont hf S).mul
      (continuous_const (y := 1/(t*δ^2*(S.2:ℝ)^2))))).indicator
      ((at_cont S).fst.measurable measurableSet_closedBall)
  exact (compact_int (payment_cont hf S Z t δ)).add hs


theorem pointwise (hf : PositiveDensity f) (ht' : 0 < t) (hd : 0 < δ)
    (S : Shell) (d : Direction) (Z v₀ : Velocity) (e : Direction) :
    (HSL.cap d (δ/2)).indicator (target f S v₀ s) e ≤
      factor d Z t δ S * Two.flux f S (cross d Z) d δ e +
      8388608 * (HSL.cap d δ).indicator (charge f S Z v₀ s t δ) e := by
  by_cases he : e ∈ HSL.cap d δ
  · rw [indicator_of_mem he]
    obtain ⟨hp,ht⟩ := projected hf ht' hd S Z he
    have hn : 0 ≤ factor d Z t δ S * Two.flux f S (cross d Z) d δ e +
        8388608 * charge f S Z v₀ s t δ e := by
      unfold charge
      linarith only [hp,small_nonneg (s := s) hf S v₀ ht' hd e]
    by_cases hh : e ∈ HSL.cap d (δ/2)
    · rw [indicator_of_mem hh]
      by_cases hs : e ∈ {e : Direction | (atDirection S e).1 ∈ closedBall v₀ s}
      · rw [target,indicator_of_mem hs,charge,cost,indicator_of_mem hs]
        exact ht hh
      rw [target,indicator_of_notMem hs]
      exact hn
    rw [indicator_of_notMem hh]
    exact hn
  have hh : e ∉ HSL.cap d (δ/2) := fun h =>
    he ((show ‖(e:Velocity) - d‖ ≤ δ/2 from h).trans (by linarith))
  rw [indicator_of_notMem he,flux_zero f S (cross d Z) hd he,indicator_of_notMem hh]
  simp

theorem bound (hf : LogSlice f c C a A L) (ht' : 0 < t) (hd : 0 < δ)
    (S : Shell) (d : Direction) (Z v₀ : Velocity) :
    (∫ e in HSL.cap d (δ/2), target f S v₀ s e ∂surface) ≤
      8388608 * ∫ e in HSL.cap d δ, charge f S Z v₀ s t δ e ∂surface := by
  have hi := (target_int hf S v₀ s).indicator (HSL.cap_meas d (δ/2))
  have hj := (compact_int (flux_cont hf S (cross d Z) d δ)).const_mul (factor d Z t δ S)
  have hk := ((charge_int hf S Z v₀ s t δ).indicator (HSL.cap_meas d δ)).const_mul 8388608
  have ht := integral_mono hi (hj.add'' hk) (pointwise hf.density ht' hd S d Z v₀)
  rwa [integral_add hj hk,integral_const_mul,flux_integral hf,mul_zero,zero_add,
    integral_const_mul,integral_indicator (HSL.cap_meas _ _),
    integral_indicator (HSL.cap_meas _ _)] at ht

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
