import FengWangKac.BoltzmannHSEnDoubling

/-! # A scale-invariant estimate for the weighted integral -/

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

theorem weighted_bound (hν : 0 < ν₀) (hp : 0 < P) (hu : ν₀ < 2*P) :
    ∃ C > (0:ℝ), ∀ ⦃g : Velocity → ℝ⦄ ⦃x : Velocity⦄ ⦃r₀ J : ℝ⦄,
      (∀ v, 0 ≤ g v) → Integrable g → 0 < r₀ → Growth g x r₀ ν₀ J →
      ∀ r ≥ r₀, (∫ v, weighted g x P r v) ≤ C * J * r^(ν₀-2*P) := by
  obtain ⟨H,hH,h⟩ := scale_choice hu
  have hH' := zero_lt_one.trans_le hH
  refine ⟨2*H^ν₀,by positivity,?_⟩
  intro g x r₀ J hg hi hr₀ hm
  let F (r : ℝ) := (∫ v, weighted g x P r v) / r^(ν₀-2*P)
  have he (A : ℝ) (r : ℝ) (hr : r₀ ≤ r) :
      F r ≤ A ↔ (∫ v, weighted g x P r v) ≤ A * r^(ν₀-2*P) :=
    div_le_iff₀ (Real.rpow_pos_of_pos (hr₀.trans_le hr) _)
  have hb : ∃ B, ∀ r ≥ r₀, F r ≤ B := by
    refine ⟨(∫ v, g v) * r₀^(-ν₀),fun r hr => (he _ _ hr).mpr ?_⟩
    have h₀ := hr₀.trans_le hr
    have hi' := integral_mono (weighted_int hg hi h₀ hp x) (hi.mul_const (r^(-(2*P))))
      (fun v => mul_le_mul_of_nonneg_left (inverse_ceiling h₀ hp _) (hg _))
    rw [integral_mul_const] at hi'
    refine hi'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr₀ hr (neg_nonpos.mpr hν.le))
        (integral_nonneg hg)) (by positivity)))
    rw [mul_assoc,← Real.rpow_add h₀]
    exact le_of_eq (by congr 2; ring)
  have hs : ∀ A, (∀ r ≥ r₀, F r ≤ A) → ∀ r ≥ r₀, F r ≤ H^ν₀*J + A / 2 := by
    intro A hA r hr
    have h₀ := hr₀.trans_le hr
    have hx := hr.trans (le_mul_of_one_le_left h₀.le hH)
    have h₁ := (he A _ hx).mp (hA _ hx)
    have h₂ : 0 ≤ A := le_trans (div_nonneg (integral_nonneg fun v =>
      mul_nonneg (hg v) (Clipped.inverse_pos h₀ P (v-x)).le) (by positivity :
        0 ≤ r^(ν₀-2*P))) (hA _ hr)
    apply (he _ _ hr).mpr
    refine (double hg hi h₀ (mul_pos hH' h₀) hp x).trans ?_
    rw [add_mul]
    refine add_le_add ((mul_le_mul_of_nonneg_left (hm _ hx) (by positivity)).trans_eq ?_)
      ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_)
    · rw [Real.mul_rpow hH'.le h₀.le,sub_eq_add_neg,Real.rpow_add h₀]
      ring
    rw [Real.mul_rpow hH'.le h₀.le]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ A * r^(ν₀-2*P) by positivity)]
  intro r hr
  rw [mul_assoc 2]
  exact (he _ _ hr).mp (iterate hb hs r hr)

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
