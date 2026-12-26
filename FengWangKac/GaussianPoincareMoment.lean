import FengWangKac.Initial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional second moment of the Maxwellian

Integration by parts against the Gaussian gives its covariance in every
direction. The integrability estimates precede this calculation to rule
out spurious identities from the convention for divergent integrals.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

theorem continuous_maxwellian : Continuous maxwellian := by
  unfold maxwellian
  fun_prop

theorem integrable_maxwellian : Integrable maxwellian :=
  Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)

private theorem hasFDerivAt_maxwellian (x : Velocity) :
    HasFDerivAt maxwellian ((-maxwellian x) • innerSL ℝ x) x := by
  convert (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
    (-(1 / 2 : ℝ))).exp.const_mul maxwellianScale⁻¹) using 1
  unfold maxwellian
  module

theorem fderiv_maxwellian (x p : Velocity) :
    fderiv ℝ maxwellian x p = -maxwellian x * ⟪p,x⟫_ℝ := by
  rw [(hasFDerivAt_maxwellian x).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply, real_inner_comm]

theorem integrable_norm_sq_maxwellian : Integrable (fun x : Velocity => ‖x‖ ^ 2 * maxwellian x) := by
  have hi : Integrable (fun x : Velocity => exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) :=
    Integrable.of_integral_ne_zero ((GaussianFourier.integral_rexp_neg_mul_sq_norm
      (by norm_num : (0 : ℝ) < 1 / 4)).trans_ne (by positivity))
  refine (hi.const_mul (4 * maxwellianScale⁻¹)).mono'
    (continuous_norm.pow 2 |>.mul continuous_maxwellian).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (maxwellian_pos x).le)]
  calc
    _ ≤ (4 * exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)) * maxwellian x := by
      apply mul_le_mul_of_nonneg_right _ (maxwellian_pos x).le
      linarith only [add_one_le_exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)]
    _ = _ := by
      rw [maxwellian, mul_mul_mul_comm, ← exp_add]
      ring_nf

theorem integrable_inner_sq_maxwellian (p : Velocity) :
    Integrable (fun x => ⟪p,x⟫_ℝ ^ 2 * maxwellian x) := by
  refine (integrable_norm_sq_maxwellian.const_mul (‖p‖ ^ 2)).mono'
    (((continuous_const.inner (𝕜 := ℝ) continuous_id).pow 2).mul
      continuous_maxwellian).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (maxwellian_pos x).le), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p x) 2)
    (maxwellian_pos x).le

theorem integral_inner_sq_maxwellian (p : Velocity) :
    (∫ x, ⟪p,x⟫_ℝ ^ 2 * maxwellian x) = ‖p‖ ^ 2 := by
  have hi := integrable_inner_sq_maxwellian p
  have hlin : Integrable (fun x => ⟪p,x⟫_ℝ * maxwellian x) := by
    refine (hi.add integrable_maxwellian).mono'
      ((continuous_const.inner (𝕜 := ℝ) continuous_id).mul
        continuous_maxwellian).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (maxwellian_pos x)]
    have h₁ : |⟪p,x⟫_ℝ| ≤ ⟪p,x⟫_ℝ ^ 2 + 1 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|⟪p,x⟫_ℝ| - 1)]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h₁ (maxwellian_pos x).le
  have he (x : Velocity) : ⟪p,x⟫_ℝ * fderiv ℝ maxwellian x p = -(⟪p,x⟫_ℝ ^ 2 * maxwellian x) := by
    rw [fderiv_maxwellian]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := innerSL ℝ p) (g := maxwellian) (v := p)
    (by simp only [ContinuousLinearMap.fderiv]; exact integrable_maxwellian.const_mul _)
    (by simp only [innerSL_apply, he]; exact hi.neg)
    hlin (innerSL ℝ p).differentiable (fun x => (hasFDerivAt_maxwellian x).differentiableAt)
  simpa only [ContinuousLinearMap.fderiv, innerSL_apply, he, real_inner_self_eq_norm_sq,
    integral_neg, integral_const_mul, integral_maxwellian, mul_one, neg_inj] using h

end FengWangKac
