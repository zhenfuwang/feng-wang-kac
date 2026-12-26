import FengWangKac.LandauSecondTransfer

/-!
# Differentiability of the Coulomb drift

After translation the inverse-square singularity is fixed. The derivative
falls on the density and has a Gaussian bound uniform on compact sets.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {K a : ℝ}

/-- A component of the vector field z / |z|³ in a fixed direction. -/
def coulombScalar (p z : Velocity) := ⟪z,p⟫_ℝ / ‖z‖ ^ 3

/-- Convolution with the inverse-square field, tested against p. -/
def coulombMoment (f : Velocity → ℝ) (v p : Velocity) :=
  ∫ w, coulombScalar p (v-w) * f w

theorem FluxWeight.moment_integrable (h : FluxWeight f K a) (v p : Velocity) :
    Integrable (fun w => coulombScalar p (v-w) * f w) := by
  have hm : Measurable (fun w => coulombScalar p (v-w)) := by
    unfold coulombScalar
    fun_prop
  refine ((fluxEnvelope_integrable h.pos v).const_mul (‖p‖ * (4 * K / bracket v ^ 2))).mono'
    (hm.aestronglyMeasurable.mul h.measurable) ?_
  filter_upwards [h.inverse_distance_bounds v, ae_velocity_ne v] with w hw hne
  have hn := norm_sub_pos_iff.mpr hne
  rw [norm_mul, coulombScalar, norm_div, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs, mul_assoc ‖p‖]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (abs_real_inner_le_norm _ _) (by positivity)) (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left hw.2 (norm_nonneg p) using 1
  field_simp

private theorem shifted_gaussian_bound (ha : 0 < a) {x y : Velocity}
    (hxy : ‖x - y‖ ≤ 1) :
    exp (-a * ‖x‖ ^ 2) ≤ exp a * exp (-(a / 2) * ‖y‖ ^ 2) := by
  have hy : ‖y‖ ≤ ‖x‖ + 1 := by linarith only [hxy, abs_le.mp (abs_norm_sub_norm_le x y)]
  have hs : ‖y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + 1) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2, sq_nonneg (‖x‖ - 1)]
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hs ha.le]

private theorem moment_shift_integrable (h : FluxWeight f K a) (x p : Velocity) :
    Integrable (fun z => coulombScalar p z * f (x-z)) := by
  simpa only [coulombScalar, sub_sub_cancel] using
    (integrable_comp_sub_left _ x).mpr (h.moment_integrable x p)

private theorem moment_shift_integral (g : Velocity → ℝ) (x p : Velocity) :
    ∫ z, coulombScalar p z * g (x-z) = coulombMoment g x p := by
  rw [coulombMoment, ← integral_sub_left_eq_self _ volume x]
  simp only [coulombScalar, sub_sub_cancel]

private theorem moment_shift_bound (ha : 0 < a) (C : ℝ) (v p : Velocity) :
    Integrable (fun z => ‖coulombScalar p z‖ * (C * exp (-(a / 2) * ‖v-z‖ ^ 2))) := by
  let g (w : Velocity) := exp (-(a / 2) * ‖w‖ ^ 2)
  have hg := gaussian_integrable_velocity (half_pos ha)
  have hw : FluxWeight g (1 * exp (a / 6) / (a / 6)) (2 * (a / 6)) := by
    refine FluxWeight.of_gaussian hg.aestronglyMeasurable zero_le_one (by positivity) ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (exp_pos _).le, one_mul, show 3 * (a / 6) = a / 2 by ring]
  refine ((moment_shift_integrable hw v p).norm.const_mul C).congr ?_
  filter_upwards with z
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ g (v-z) from (exp_pos _).le)]
  unfold g
  ring

/-- Differentiation after freezing the singularity in the integration variable. -/
theorem FluxWeight.moment_derivative_transfer (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v p : Velocity) :
    DifferentiableAt ℝ (fun x => coulombMoment f x p) v ∧
    ∀ q, Integrable (fun z => coulombScalar p z * fderiv ℝ f (v-z) q) ∧
      fderiv ℝ (fun x => coulombMoment f x p) v q =
        ∫ z, coulombScalar p z * fderiv ℝ f (v-z) q := by
  let F (x z : Velocity) := coulombScalar p z * f (x-z)
  let D (z : Velocity) := coulombScalar p z • fderiv ℝ f (v-z)
  let Z (z : Velocity) := ‖coulombScalar p z‖ * (B * exp a * exp (-(a / 2) * ‖v-z‖ ^ 2))
  have hi (x) : Integrable (F x) := moment_shift_integrable h x p
  have hm : AEStronglyMeasurable D volume := by
    have hk : Measurable (coulombScalar p) := by
      unfold coulombScalar
      fun_prop
    exact hk.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hlip : ∀ᵐ z ∂volume, ∀ x ∈ ball v 1, ‖F x z - F v z‖ ≤ Z z * ‖x-v‖ := by
    filter_upwards with z
    intro x hx
    have hbd (y) (hy : y ∈ closedBall (v-z) 1) :
        ‖fderiv ℝ f y‖ ≤ B * exp a * exp (-(a/2) * ‖v-z‖ ^ 2) := by
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mul_assoc]
      exact (hb y).trans (mul_le_mul_of_nonneg_left (shifted_gaussian_bound h.pos hy) hB)
    have hs := (convex_closedBall (v-z) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) hbd (x := v-z) (y := x-z) (mem_closedBall_self zero_le_one)
      (by simpa only [mem_closedBall, dist_sub_right] using (mem_ball.mp hx).le)
    rw [sub_sub_sub_cancel_right] at hs
    unfold F Z
    rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hdiff : ∀ᵐ z ∂volume, HasFDerivAt (fun x => F x z) (D z) v := by
    filter_upwards with z
    have he := ((hd (v-z)).hasFDerivAt.comp v
      ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const z)).const_mul (coulombScalar p z)
    simpa [F, D, Function.comp_def] using he
  obtain ⟨hdint, he⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' zero_lt_one
    (fun x _ => (hi x).aestronglyMeasurable) (hi v) hm hlip
    (moment_shift_bound h.pos (B * exp a) v p) hdiff
  have heq : (fun x => ∫ z, F x z) = fun x => coulombMoment f x p :=
    funext fun x => moment_shift_integral _ x p
  rw [heq] at he
  refine ⟨he.differentiableAt, fun q => ⟨hdint.apply_continuousLinearMap q, ?_⟩⟩
  rw [he.fderiv, ContinuousLinearMap.integral_apply hdint]
  rfl

end FengWangKac
