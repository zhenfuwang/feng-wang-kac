import FengWangKac.SharpGeometryAffine
import FengWangKac.SharpGhostSample

/-!
# Anisotropic estimates for the Coulomb projection
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}


theorem dual_cauchy (u p z : Velocity) :
    ⟪p,z⟫_ℝ ^ 2 ≤ metricSq u p * dualSq u z := by
  by_cases hp : p = 0
  · simp [hp,metricSq]
  have hm : 0 < metricSq u p := mul_pos (weight_pos _)
    (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hp) _) (sq_nonneg _))
  have h := metricSq_nonneg u ((-⟪p,z⟫_ℝ / metricSq u p) • p + liftDual u z)
  rw [metricSq_expand,metricPair_lift,metricSq_lift] at h
  field_simp at h
  linarith only [h]

theorem coulomb_energy (z p : Velocity) :
    ⟪p,coulomb z p⟫_ℝ = ‖z‖*‖coulomb z p‖^2 := by
  by_cases hz : z = 0
  · simp [hz]
  have h : ‖coulomb z p‖^2 = ‖z‖⁻¹ * ⟪p,coulomb z p⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [coulomb]
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,coulomb_orthogonal,
      mul_zero,sub_zero]
  rw [h,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz)]

theorem projection_inner (v w p : Velocity) :
    ⟪v,coulomb (v-w) p⟫_ℝ = ⟪w,coulomb (v-w) p⟫_ℝ :=
  sub_eq_zero.mp ((inner_sub_left _ _ _).symm.trans (coulomb_orthogonal _ _))

theorem projection_factor (v z : Velocity) :
    ‖z‖^2 + ⟪v,z⟫_ℝ^2 ≤ bracket v ^ 2 * ‖z‖^2 := by
  rw [bracket_sq,add_mul,one_mul,← mul_pow]
  exact add_le_add le_rfl (sq_le_sq.mpr
    ((abs_real_inner_le_norm _ _).trans (le_abs_self _)))

theorem projection_dual (hu : u = v ∨ u = w) (p : Velocity) :
    dualSq u (coulomb (v-w) p) ≤
      bracket u * (min (bracket v) (bracket w))^2 * ‖coulomb (v-w) p‖^2 := by
  let y := coulomb (v-w) p
  have he : ⟪v,y⟫_ℝ = ⟪w,y⟫_ℝ := projection_inner _ _ _
  have hu' : ⟪u,y⟫_ℝ = ⟪v,y⟫_ℝ := by rcases hu with rfl|rfl; rfl; exact he.symm
  change dualSq u y ≤ _ * ‖y‖^2
  rw [dualSq,hu',mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (bracket_pos _).le
  rcases le_total (bracket v) (bracket w) with h|h
  · rw [min_eq_left h]
    exact projection_factor _ _
  rw [min_eq_right h,he]
  exact projection_factor _ _

end FengWangKac.Sharp.DualFlux
