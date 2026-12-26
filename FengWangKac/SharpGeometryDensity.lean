import FengWangKac.SharpGeometryExpansion
import FengWangKac.SharpGeometryDerivative

/-!
# Density divergence of the affine fields
-/

noncomputable section
open scoped InnerProductSpace
namespace FengWangKac.Sharp

theorem weightedDiv_eq {f : Velocity → ℝ} (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (v : Velocity) (q : AffineMode) :
    ⟪weightedDiv f v,q⟫_ℝ =
      (f v)⁻¹ * velocityDivergence (fun w => f w • weight w • affine w q) v := by
  let A : Velocity → AffineMode := fun _ => q
  have ha : DifferentiableAt ℝ A v := differentiableAt_const _
  have he := modeField_error f ha
  have hz : fderiv ℝ A v = 0 := by simp [A]
  rw [hz,norm_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at he
  have hw : DifferentiableAt ℝ (modeField A) v :=
    (contDiff_weight.differentiable le_rfl v).smul
      ((contDiff_affine.differentiable le_rfl v).clm_apply ha)
  change ⟪weightedDiv f v,A v⟫_ℝ =
    (f v)⁻¹ * velocityDivergence (fun w => f w • modeField A w) v
  rw [← he,velocityDivergence_smul (hd v) hw,gradient_eq_density_smul_logGradient hd hp,
    real_inner_smul_left,real_inner_comm (modeField A v),← mul_add,inv_mul_cancel_left₀ (hp v).ne']

end FengWangKac.Sharp
