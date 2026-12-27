import FengWangKac.CoulombTracePolar
import FengWangKac.SharpCommonTaylor
import FengWangKac.CollisionIntegrability
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # An integrable majorant for the local inverse-square kernel -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}
open Set

def radialCost (z : Velocity) := if ‖z‖ < 3 then ‖z‖^(-(8:ℝ)/3) else 0

theorem radial_nonneg (z : Velocity) : 0 ≤ radialCost z := by
  unfold radialCost
  split <;> positivity

theorem radial_int : Integrable radialCost := by
  let F (r : ℝ) := if r < 3 then r^(-(8:ℝ)/3) else 0
  change Integrable (fun z : Velocity => F ‖z‖)
  rw [integrable_fun_norm_addHaar]
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (by norm_num : (0:ℝ) < 3)).mpr (by norm_num : (-1:ℝ) < -2/3)
  refine (hi.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  by_cases hh : r < 3
  · simp only [indicator_of_mem (show r ∈ Ioo (0:ℝ) 3 from ⟨hp,hh⟩),F,if_pos hh,
      Velocity,finrank_euclideanSpace_fin,smul_eq_mul]
    norm_num
    rw [← Real.rpow_two,← Real.rpow_add hp]
    norm_num
  simp [F,hh,hp]

theorem radial_young {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    x / r^2 ≤ x^4 + r^(-(8:ℝ)/3) := by
  have he : (r^(-(2:ℝ)/3)) ^ (3:ℕ) = (r^2)⁻¹ := by
    rw [← Real.rpow_mul_natCast hr.le]
    rw [show -(2:ℝ)/3 * ↑(3:ℕ) = -2 by norm_num,Real.rpow_neg hr.le,Real.rpow_two]
  have hf : (r^(-(2:ℝ)/3)) ^ (4:ℕ) = r^(-(8:ℝ)/3) := by
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  rw [div_eq_mul_inv,← he,← hf]
  rcases le_total x (r^(-(2:ℝ)/3)) with h|h
  · exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
      (by rw [← pow_succ']; exact le_add_of_nonneg_left (by positivity))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) hx).trans
    (by rw [← pow_succ']; exact le_add_of_nonneg_right (by positivity))

end FengWangKac.Sharp.Difference
