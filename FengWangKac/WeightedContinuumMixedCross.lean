import FengWangKac.WeightedContinuumMixedBasic

/-!
# Positivity after inserting the mixed moment

For a fixed velocity the cross product is a linear map of the score.
Testing against the mixed moment gives the sum of the squared norms of
the transformed columns. Integrating the resulting nonnegative function
in the remaining velocity preserves the sign.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Continuum

variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D : ℝ}

theorem Data.mixed_transformed (h : Data f p D) (L : Velocity →L[ℝ] Velocity) :
    (∫ w, ⟪L (p w),L (mixedMap f p w)⟫_ℝ * f w) =
      ∑ i, ‖L (∫ w, mixedColumn f p i w)‖ ^ 2 := by
  let Q (i : Fin 3) := (innerSL ℝ (L (∫ w, mixedColumn f p i w))).comp L
  have he (w : Velocity) : ⟪L (p w),L (mixedMap f p w)⟫_ℝ * f w =
      ∑ i, Q i (mixedColumn f p i w) := by
    rw [mixedMap_sum,map_sum,inner_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    change ⟪L (p w),L _⟫_ℝ * f w = ⟪L _, L (w i • f w • p w)⟫_ℝ
    rw [real_inner_comm _ (L (p w)),map_smul,map_smul,map_smul,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right]
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => (Q i).integrable_comp (h.mixedColumn_int i))]
  refine sum_congr rfl fun i _ => ?_
  exact ((Q i).integral_comp_comm (h.mixedColumn_int i)).trans (real_inner_self_eq_norm_sq (L (∫ w, mixedColumn f p i w)))

/-- Applying a fixed linear map to the velocity gives another field with
linear growth for which the pairwise integral estimates hold. -/
theorem Data.linear (h : Data f p D) (T : Velocity →L[ℝ] Velocity) :
    Data f T (‖T‖ + 1) := by
  refine ⟨h.density,h.pos,T.continuous,by positivity,fun v => ?_,h.fourth⟩
  exact (T.le_opNorm v).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (norm_le_bracket _) (norm_nonneg _) (by positivity))

theorem Data.mixed_cross_int (h : Data f p D) :
    Integrable (fun w => (∫ v, ⟪cross v (p w),cross v (mixedMap f p w)⟫_ℝ * f v) * f w) := by
  have hi := h.pairInner_int h.offDiagonal_growth (h.linear (mixedMap f p)).offDiagonal_growth
  simp_rw [← integral_mul_const]
  exact hi.integral_prod_right

theorem Data.mixed_cross_nonneg (h : Data f p D) :
    0 ≤ ∫ w, (∫ v, ⟪cross v (p w),cross v (mixedMap f p w)⟫_ℝ * f v) * f w := by
  have hi := h.pairInner_int h.offDiagonal_growth (h.linear (mixedMap f p)).offDiagonal_growth
  simp_rw [← integral_mul_const]
  change 0 ≤ ∫ w, ∫ v, pairInner f (offDiagonal p) (offDiagonal (mixedMap f p)) (v,w)
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  apply integral_nonneg
  intro v
  change 0 ≤ ∫ w, ⟪cross v (p w),cross v (mixedMap f p w)⟫_ℝ * f v * f w
  simp_rw [mul_right_comm _ (f v), integral_mul_const]
  refine mul_nonneg ?_ (h.pos v).le
  exact le_trans (sum_nonneg fun i _ => sq_nonneg _)
    (h.mixed_transformed (cross v).toContinuousLinearMap).symm.le

end FengWangKac.Continuum
