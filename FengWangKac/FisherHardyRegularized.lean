import FengWangKac.FisherHardyField

/-!
# Fisher information controls the regularized inverse square

Multiplying the radial field by the density produces a globally
integrable divergence. Completing a square gives an estimate with
constant one, independent of the center and the regularization.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.FisherHardy

variable {ε : ℝ} {f : Velocity → ℝ}

theorem pointwise (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (he : 0 < ε) (y v : Velocity) :
    radius ε y v * f v ≤ ‖logGradient f v‖ ^ 2 * f v +
      2 * velocityDivergence (fun x => f x • field ε y x) v := by
  rw [velocityDivergence_smul (hd v) (field_diff he y v),
    gradient_eq_density_smul_logGradient hd hp,real_inner_smul_left]
  have h := sq_nonneg ‖logGradient f v + field ε y v‖
  rw [norm_add_sq_real] at h
  linarith only [mul_le_mul_of_nonneg_right (divergence_lower he y v) (hp v).le,
    mul_le_mul_of_nonneg_right (norm_field_sq he y v) (hp v).le,
    mul_nonneg h (hp v).le]

theorem norm_derivative_weighted (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (he : 0 < ε) (y v : Velocity) :
    ‖fderiv ℝ (fun x => f x • field ε y x) v‖ ≤
      (3 * ε⁻¹) * f v + (1 + ε⁻¹) * (f v + ‖logGradient f v‖ ^ 2 * f v) := by
  rw [fderiv_fun_smul (hd v) (field_diff he y v)]
  refine (norm_add_le _ _).trans ?_
  have h : ‖gradient f v‖ = ‖fderiv ℝ f v‖ := (toDual ℝ Velocity).symm.norm_map _
  rw [norm_smul,Real.norm_of_nonneg (hp v).le,
    ContinuousLinearMap.norm_smulRight_apply,← h,gradient_eq_density_smul_logGradient hd hp,
    norm_smul,Real.norm_of_nonneg (hp v).le,mul_comm (f v),mul_comm (f v * _)]
  refine add_le_add (mul_le_mul_of_nonneg_right (norm_derivative he y v) (hp v).le)
    (mul_le_mul (norm_field he y v) ?_ (mul_nonneg (hp v).le (norm_nonneg _)) (by positivity))
  linarith only [mul_nonneg (sq_nonneg (‖logGradient f v‖ - 1/2)) (hp v).le, hp v]

theorem regularized (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hi : Integrable f) (hF : Integrable (fun v => ‖logGradient f v‖ ^ 2 * f v))
    (he : 0 < ε) (y : Velocity) :
    Integrable (fun v => radius ε y v * f v) ∧
      (∫ v, radius ε y v * f v) ≤ ∫ v, ‖logGradient f v‖ ^ 2 * f v := by
  have hr : Differentiable ℝ (radius ε y) := fun v => (radius_deriv he y v).differentiableAt
  have hj : Integrable (fun v => radius ε y v * f v) := by
    refine (hi.const_mul ε⁻¹).mono' (hr.continuous.mul hd.continuous).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (radius_pos he y v).le (hp v).le)]
    exact mul_le_mul_of_nonneg_right (radius_le he y v) (hp v).le
  have hx : Differentiable ℝ (fun x => f x • field ε y x) := hd.smul (field_diff he y)
  have h₁ : Integrable (fun x => f x • field ε y x) := by
    refine (hi.const_mul (1 + ε⁻¹)).mono' hx.continuous.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_smul,Real.norm_of_nonneg (hp v).le,mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_field he y v) (hp v).le
  have h₂ : Integrable (fun v => ‖fderiv ℝ (fun x => f x • field ε y x) v‖) := by
    refine ((hi.const_mul (3 * ε⁻¹)).add ((hi.add hF).const_mul (1 + ε⁻¹))).mono'
      (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_norm]
    exact norm_derivative_weighted hd hp he y v
  obtain ⟨hdiv,hz⟩ := integral_velocityDivergence hx h₁ h₂
  refine ⟨hj,(integral_mono hj (hF.add'' (hdiv.const_mul 2)) (pointwise hd hp he y)).trans_eq ?_⟩
  rw [integral_add hF (hdiv.const_mul 2),integral_const_mul,hz,mul_zero,add_zero]

end FengWangKac.FisherHardy
