import FengWangKac.SharpGhostSample

/-!
# Averaging an independent copy with a weight independent of the copy
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
theorem mean_square {F : α → E} {b : ℝ} (hb : 0 ≤ b) (hf : Integrable F μ)
    (hi : Integrable (fun x => b * ‖F x‖^2) μ) :
    b * ‖∫ x, F x ∂μ‖^2 ≤ ∫ x, b * ‖F x‖^2 ∂μ := by
  let t := ∫ x, ‖F x‖ ∂μ
  have hle : ∀ x, 2*b*t * ‖F x‖ - b*t^2 ≤ b * ‖F x‖^2 := by
    intro x
    nlinarith [mul_nonneg hb (sq_nonneg (‖F x‖-t))]
  have hs := integral_mono ((hf.norm.const_mul (2*b*t)).sub (integrable_const (b*t^2))) hi hle
  simp only [Pi.sub_apply] at hs
  rw [integral_sub (hf.norm.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul] at hs
  calc
    _ ≤ b * t^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2) hb
    _ = 2*b*t*t - b*t^2 := by ring
    _ ≤ _ := hs

theorem centered_norm {F : α → E} {b : ℝ} (x : E) (hb : 0 ≤ b) (hf : Integrable F μ)
    (hi : Integrable (fun y => b * ‖x - F y‖^2) μ) :
    b * ‖x - ∫ y, F y ∂μ‖^2 ≤ ∫ y, b * ‖x - F y‖^2 ∂μ := by
  have hs := mean_square (F := fun y => x - F y) hb ((integrable_const _).sub hf) hi
  rw [integral_sub (integrable_const _) hf,integral_const,
    measureReal_univ_eq_one,one_smul] at hs
  exact hs

end FengWangKac.Sharp.Ghost
