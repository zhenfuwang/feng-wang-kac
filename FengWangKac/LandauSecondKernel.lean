import FengWangKac.LandauDerivativeAnisotropicKernel

/-!
# Difference of two first derivatives of the Coulomb form

For the second derivative of the convolution in Lemma 2.7 we subtract
the value of the differentiated kernel at the observation velocity.
Its angular part is Lipschitz on the unit sphere. After subtraction the
only singularities left to integrate are inverse squares.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace FengWangKac

private def angular (p q u : Velocity) : ℝ :=
  2 * ⟪cross u p, cross q p⟫_ℝ - 3 * ‖cross u p‖ ^ 2 * ⟪u, q⟫_ℝ

private theorem angular_formula (p q : Velocity) {z : Velocity} (hz : z ≠ 0) :
    fderiv ℝ (landauKernel p) z q = angular p q (‖z‖⁻¹ • z) / ‖z‖ ^ 2 := by
  have hn := norm_pos_iff.mpr hz
  rw [landauKernel_derivative p q hz, angular, map_smul, LinearMap.smul_apply,
    real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_left]
  field_simp

private theorem cross_unit_le (p : Velocity) {u : Velocity} (hu : ‖u‖ = 1) :
    ‖cross u p‖ ≤ ‖p‖ := by simpa [hu] using cross_le_product u p

private theorem angular_diff (p q : Velocity) {u v : Velocity} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |angular p q u - angular p q v| ≤ 11 * ‖p‖ ^ 2 * ‖q‖ * ‖u-v‖ := by
  have hx := cross_unit_le p hu
  have hy := cross_unit_le p hv
  have hr : ‖cross u p - cross v p‖ ≤ ‖u-v‖ * ‖p‖ := by
    simpa only [map_sub, LinearMap.sub_apply] using cross_le_product (u-v) p
  have hs : |‖cross u p‖ ^ 2 - ‖cross v p‖ ^ 2| ≤ ‖u-v‖ * ‖p‖ * (2 * ‖p‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖cross u p‖ + ‖cross v p‖)]
    exact mul_le_mul (show ‖cross u p‖ + ‖cross v p‖ ≤ 2 * ‖p‖ by linarith)
      ((abs_norm_sub_norm_le _ _).trans hr) (abs_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
  have h₁ : |⟪cross u p, cross q p⟫_ℝ - ⟪cross v p, cross q p⟫_ℝ| ≤
      ‖u-v‖ * ‖p‖ * (‖q‖ * ‖p‖) := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hr (cross_le_product _ _) (norm_nonneg _) (by positivity))
  have h₂ : |(‖cross u p‖ ^ 2 - ‖cross v p‖ ^ 2) * ⟪u,q⟫_ℝ| ≤
      ‖u-v‖ * ‖p‖ * (2 * ‖p‖) * ‖q‖ := by
    rw [abs_mul]
    exact mul_le_mul hs (by simpa [hu] using abs_real_inner_le_norm u q)
      (abs_nonneg _) (by positivity)
  have h₃ : |‖cross v p‖ ^ 2 * (⟪u,q⟫_ℝ - ⟪v,q⟫_ℝ)| ≤ ‖p‖ ^ 2 * (‖u-v‖ * ‖q‖) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← inner_sub_left]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy 2) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (sq_nonneg _)
  unfold angular
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
    (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2]

private theorem unit_diff {y z : Velocity} (hy : y ≠ 0) (hz : z ≠ 0) :
    ‖y‖ * ‖‖z‖⁻¹ • z - ‖y‖⁻¹ • y‖ ≤ 2 * ‖z-y‖ := by
  let u := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  have he : ‖y‖ • (u - ‖y‖⁻¹ • y) = z-y + (‖y‖ - ‖z‖) • u := by
    have hr : ‖z‖ • u = z := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
    rw [smul_sub, smul_inv_smul₀ (norm_ne_zero_iff.mpr hy), sub_smul, hr]
    abel
  change ‖y‖ * ‖u - _‖ ≤ _
  rw [← norm_smul_of_nonneg (norm_nonneg y), he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one, abs_sub_comm, two_mul]
  exact add_le_add le_rfl (abs_norm_sub_norm_le _ _)

private theorem inverse_square_diff {y z : Velocity} (hy : y ≠ 0) (hz : z ≠ 0) :
    ‖y‖ * |(‖z‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹| ≤
      2 * ‖z-y‖ * ((‖z‖ ^ 2)⁻¹ + (‖y‖ ^ 2)⁻¹) := by
  have hy' := norm_pos_iff.mpr hy
  have hz' := norm_pos_iff.mpr hz
  rw [← one_div, ← one_div, div_sub_div _ _ (by positivity) (by positivity),
    one_mul, mul_one, sq_sub_sq, abs_div, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ‖y‖ + ‖z‖), abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 2 * ‖y‖ ^ 2), abs_sub_comm]
  have hb : ‖y‖ * (‖y‖ + ‖z‖) ≤ 2 * (‖z‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖y‖ - ‖z‖), sq_nonneg ‖z‖, sq_nonneg ‖y‖]
  field_simp
  linarith only [mul_le_mul hb (abs_norm_sub_norm_le z y) (abs_nonneg _) (by positivity)]

private theorem angular_at_ray_le (p q : Velocity) {y : Velocity} (hy : y ≠ 0) :
    |angular p q (‖y‖⁻¹ • y)| ≤ 10 * ‖p‖ ^ 2 * ‖q‖ := by
  have h := ((fderiv ℝ (landauKernel p) y).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right (landauKernel_derivative_le p hy) (norm_nonneg _))
  have hy' := norm_pos_iff.mpr hy
  rwa [angular_formula p q hy, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖y‖),
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at h

/-- Global difference estimate. Multiplication by the observation norm
gains a full power without creating a nonintegrable cubic singularity. -/
theorem landauKernel_derivative_difference (p q : Velocity) {y z : Velocity}
    (hy : y ≠ 0) (hz : z ≠ 0) :
    ‖y‖ * |fderiv ℝ (landauKernel p) z q - fderiv ℝ (landauKernel p) y q| ≤
      42 * ‖p‖ ^ 2 * ‖q‖ * ‖z-y‖ * ((‖z‖ ^ 2)⁻¹ + (‖y‖ ^ 2)⁻¹) := by
  let A := angular p q (‖z‖⁻¹ • z)
  let B := angular p q (‖y‖⁻¹ • y)
  let U := (‖z‖ ^ 2)⁻¹
  let V := (‖y‖ ^ 2)⁻¹
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have h₁ : ‖y‖ * |A - B| ≤ 22 * ‖p‖ ^ 2 * ‖q‖ * ‖z-y‖ := by
    have hz' : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
    have hy' : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy
    refine (mul_le_mul_of_nonneg_left (angular_diff p q hz' hy') (norm_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (unit_diff hy hz)
      (by positivity : 0 ≤ ‖p‖ ^ 2 * ‖q‖)]
  have h₂ : |B| * (‖y‖ * |U - V|) ≤
      10 * ‖p‖ ^ 2 * ‖q‖ * (2 * ‖z-y‖ * (U + V)) :=
    mul_le_mul (angular_at_ray_le p q hy) (inverse_square_diff hy hz)
      (by positivity) (by positivity)
  rw [angular_formula p q hz, angular_formula p q hy, div_eq_mul_inv, div_eq_mul_inv]
  change ‖y‖ * |A * U - B * V| ≤ _ * (U + V)
  rw [show A * U - B * V = (A - B) * U + B * (U - V) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (norm_nonneg _)).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hU]
  linarith only [mul_le_mul_of_nonneg_right h₁ hU, h₂,
    show 0 ≤ ‖p‖ ^ 2 * ‖q‖ * ‖z-y‖ * V by positivity]

end FengWangKac
