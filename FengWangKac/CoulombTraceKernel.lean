import FengWangKac.LandauDerivativeAnisotropicKernel

/-!
# Divergence of the Coulomb matrix off the origin

Differentiate the symmetric bilinear form by polarization. In the
contraction the derivative of the radial power cancels the trace term,
leaving the factor minus two in dimension three.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

/-- The first variation of the bilinear Coulomb kernel from polarization. -/
def coulombVariation (p q z r : Velocity) : ℝ :=
  (fderiv ℝ (landauKernel (p+q)) z r - fderiv ℝ (landauKernel p) z r -
    fderiv ℝ (landauKernel q) z r) / 2

theorem coulombVariation_formula (p q : Velocity) {z : Velocity} (hz : z ≠ 0) :
    coulombVariation p q z p =
      -(2 * ⟪z,p⟫_ℝ * ⟪p,q⟫_ℝ + ‖p‖ ^ 2 * ⟪z,q⟫_ℝ) / ‖z‖ ^ 3 +
      3 * ⟪z,p⟫_ℝ ^ 2 * ⟪z,q⟫_ℝ / ‖z‖ ^ 5 := by
  have hn := norm_pos_iff.mpr hz
  simp only [coulombVariation, landauKernel_derivative _ _ hz, cross_inner, cross_norm_sq,
    norm_add_sq_real, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm p q]
  field_simp
  ring

theorem coulombVariation_trace (q : Velocity) {z : Velocity} (hz : z ≠ 0) :
    (∑ i : Fin 3, coulombVariation (EuclideanSpace.single i 1) q z
      (EuclideanSpace.single i 1)) = -2 * (⟪z,q⟫_ℝ / ‖z‖ ^ 3) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : ‖e i‖ = 1 := e.orthonormal.1 i
  have ee (i : Fin 3) : e i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply _ _ _
  simp_rw [← ee]
  simp only [coulombVariation_formula _ _ hz, he, one_pow, one_mul, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_neg_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc (2 : ℝ), ← Finset.mul_sum, ← Finset.sum_mul,
    e.sum_sq_inner_left, e.sum_inner_mul_inner]
  have hn := norm_pos_iff.mpr hz
  norm_num
  field_simp
  ring

/-- Common rule for differentiating the polarization identity. -/
theorem fderiv_polarization {f g h : Velocity → ℝ} {x : Velocity} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (r : Velocity) :
    fderiv ℝ (fun y => (f y - g y - h y) / 2) x r =
      (fderiv ℝ f x r - fderiv ℝ g x r - fderiv ℝ h x r) / 2 := by
  have he := ((hf.hasFDerivAt.sub hg.hasFDerivAt).sub hh.hasFDerivAt).const_mul ((2 : ℝ)⁻¹)
  simp only [Pi.sub_apply] at he
  simp only [div_eq_inv_mul, he.fderiv, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul]

end FengWangKac
