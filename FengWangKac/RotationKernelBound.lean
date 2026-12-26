import FengWangKac.RotationCutoffCost

/-!
# Uniform inverse-cube bounds for the regularized angular weight

At nonzero relative velocity the unregularized factor is exactly the
inverse cube. At the origin both sides vanish under the convention
that the inverse of zero is zero.
-/

noncomputable section
open Real

namespace FengWangKac.Rotation

variable {s : ℝ}

theorem core_zero (r : Velocity) : ‖r‖^2 * core 0 r = (‖r‖^3)⁻¹ := by
  by_cases h : r = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  rw [core,zero_add,← Real.rpow_natCast_mul hn.le,
    show (↑(2:ℕ) : ℝ) * (-5/2:ℝ) = -(↑(5:ℕ) : ℝ) by norm_num,
    Real.rpow_neg hn.le,Real.rpow_natCast]
  field_simp

theorem core_le (hs : 0 < s) (r : Velocity) : ‖r‖^2 * core s r ≤ (‖r‖^3)⁻¹ := by
  by_cases h : r = 0
  · simp [h]
  rw [← core_zero,core,core,zero_add]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (pow_pos (norm_pos_iff.mpr h) 2) (le_add_of_nonneg_left hs.le) (by norm_num)) (sq_nonneg _)

theorem kernel_le (hs : 0 < s) (r : Velocity) : kernel s r ≤ (‖r‖^3)⁻¹ := by
  rw [kernel,shell,mul_left_comm]
  exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (core_pos hs r).le)
    (mask_le s r)).trans (core_le hs r)

theorem kernel_mul_cube_le (hs : 0 < s) (r : Velocity) : kernel s r * ‖r‖^3 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (kernel_le hs r) (by positivity)).trans ?_
  by_cases h : r = 0
  · simp [h]
  · exact le_of_eq (inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)))

end FengWangKac.Rotation
