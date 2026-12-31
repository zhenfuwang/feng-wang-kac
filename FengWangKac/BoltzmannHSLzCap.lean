import FengWangKac.BoltzmannHSLzBounds

/-! # A local shell estimate for the angular Fisher information -/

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


theorem rawTarget_cont (hf : LogSlice f c C a A L) (S : Shell) :
    Continuous (rawTarget f S) :=
  (likelihood_cont hf _).mul ((Continuum.continuous_cross continuous_subtype_val
    ((logGradient_cont hf).comp (at_cont S).fst)).norm.pow 2)

theorem cost_cont (hf : LogSlice f c C a A L) (S : Shell) (Z : Velocity) (δ : ℝ) :
    Continuous (cost f S Z δ) := by
  have h₁ := (logGradient_cont hf).comp (at_cont S).fst
  have h₂ := (logGradient_cont hf).comp (at_cont S).snd
  exact (likelihood_cont hf _).mul
    ((((((h₁.add h₂).sub continuous_const).norm.pow 2).add
      (continuous_const.mul (h₁.norm.pow 2))).add (h₂.norm.pow 2)).add continuous_const)

theorem rawTarget_nonneg (hf : PositiveDensity f) (S : Shell) (e : Direction) :
    0 ≤ rawTarget f S e := mul_nonneg (product_pos hf _).le (sq_nonneg _)

theorem cap_pointwise (hf : PositiveDensity f) (hd : 0 < δ)
    (S : Shell) (d : Direction) (Z : Velocity) (e : Direction) :
    (HSL.cap d (δ/2)).indicator (rawTarget f S) e ≤
      8 * transport f S (cross d Z) d δ e +
      1024 * (HSL.cap d δ).indicator (cost f S Z δ) e := by
  have hh : (HSL.cap d (δ/2)).indicator (rawTarget f S) e ≤
      2 * (bump d δ e ^ 2 * rawTarget f S e) := by
    have hi := rawTarget_nonneg hf S e
    by_cases he : e ∈ HSL.cap d (δ/2)
    · rw [indicator_of_mem he]
      linarith only [mul_le_mul_of_nonneg_right (bump_large hd he) hi]
    rw [indicator_of_notMem he]
    positivity
  by_cases he : e ∈ HSL.cap d δ
  · rw [indicator_of_mem he]
    have ht := tangential (logGradient f (atDirection S e).1) (logGradient f (atDirection S e).2)
      Z hd (show 0 < (S.2:ℝ) from S.2.property) he
    have hk := mul_le_mul_of_nonneg_left ht (product_pos hf (atDirection S e)).le
    refine hh.trans ?_
    unfold rawTarget transport likelihood cost curl difference parallel
    linarith only [hk]
  rw [indicator_of_notMem he,transport_zero f S (cross d Z) hd he]
  rw [bump_zero hd he] at hh
  simpa using hh

theorem compact_int {F : Direction → ℝ} (h : Continuous F) : Integrable F surface :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A cap of chord radius half the chosen scale has angular Fisher cost
controlled by the score discrepancy on the full cap. No regularity or size
restriction is imposed on the frozen vector. -/
theorem cap_bound (hf : LogSlice f c C a A L) (hd : 0 < δ) (_hu : δ ≤ 1)
    (S : Shell) (d : Direction) (Z : Velocity) :
    (∫ e in HSL.cap d (δ/2), rawTarget f S e ∂surface) ≤
      1024 * ∫ e in HSL.cap d δ, cost f S Z δ e ∂surface := by
  have hi := (compact_int (rawTarget_cont hf S)).indicator (HSL.cap_meas d (δ/2))
  have hj := (compact_int (transport_cont hf S (cross d Z) d δ)).const_mul 8
  have hk := ((compact_int (cost_cont hf S Z δ)).indicator (HSL.cap_meas d δ)).const_mul 1024
  have ht := integral_mono hi (hj.add'' hk) (cap_pointwise hf.density hd S d Z)
  rwa [integral_add hj hk,integral_const_mul,transport_integral hf,mul_zero,zero_add,
    integral_const_mul,integral_indicator (HSL.cap_meas _ _),
    integral_indicator (HSL.cap_meas _ _)] at ht

end Fisher.LocalCap
end FengWangKac.Boltzmann
