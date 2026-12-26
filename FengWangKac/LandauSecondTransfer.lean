import FengWangKac.LandauDerivative
import FengWangKac.LandauMassFlux

/-!
# Transfer of one derivative to the velocity density

Changing variables fixes the singularity at the origin. The Gaussian
envelope on the derivative of the density can then be used uniformly
on a neighborhood to differentiate the integral. Integration by parts
against one supplies the cancellation needed by Lemma 2.7.
-/

noncomputable section
open MeasureTheory Real Metric Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {K a G : ℝ}

/-- The score bound gives Gaussian decay of the ordinary derivative. -/
theorem FluxWeight.gaussian_derivative (h : FluxWeight f K a) (hd : Differentiable ℝ f)
    (hp : ∀ w, 0 < f w) (hG : 0 ≤ G) (hgrad : ∀ w, ‖logGradient f w‖ ≤ G * bracket w)
    (w : Velocity) : ‖fderiv ℝ f w‖ ≤ G * K * exp (-a * ‖w‖ ^ 2) := by
  have he : ‖gradient f w‖ = ‖fderiv ℝ f w‖ := (toDual ℝ Velocity).symm.norm_map _
  rw [← he, gradient_eq_density_smul_logGradient hd hp, norm_smul]
  have hs : bracket w ≤ bracket w ^ 2 := le_self_pow₀ (bracket_ge_one w) (by decide)
  have hb := (mul_le_mul_of_nonneg_left hs (norm_nonneg (f w))).trans
    (h.pointwise_bound hd.continuous w)
  refine (mul_le_mul_of_nonneg_left (hgrad w) (norm_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hb hG]

private theorem shifted_gaussian_bound (ha : 0 < a) {x y : Velocity}
    (hxy : ‖x - y‖ ≤ 1) :
    exp (-a * ‖x‖ ^ 2) ≤ exp a * exp (-(a / 2) * ‖y‖ ^ 2) := by
  have hy : ‖y‖ ≤ ‖x‖ + 1 := by linarith only [hxy, abs_le.mp (abs_norm_sub_norm_le x y)]
  have hs : ‖y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + 1) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2, sq_nonneg (‖x‖ - 1)]
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hs ha.le]

private theorem landau_shift_integrable (h : FluxWeight f K a) (x p : Velocity) :
    Integrable (fun z => landauKernel p z * f (x-z)) := by
  simpa only [landauKernel, sub_sub_cancel] using
    (integrable_comp_sub_left _ x).mpr (h.landau_integrable x p)

private theorem landau_shift_integral (g : Velocity → ℝ) (x p : Velocity) :
    ∫ z, landauKernel p z * g (x-z) = landauQuadratic g x p := by
  rw [landauQuadratic, ← integral_sub_left_eq_self _ volume x]
  simp only [landauKernel, sub_sub_cancel]

private theorem landau_shift_bound (ha : 0 < a) (C : ℝ) (v p : Velocity) :
    Integrable (fun z => ‖landauKernel p z‖ * (C * exp (-(a / 2) * ‖v-z‖ ^ 2))) := by
  let g (w : Velocity) := exp (-(a / 2) * ‖w‖ ^ 2)
  have hg := gaussian_integrable_velocity (half_pos ha)
  have hw : FluxWeight g (1 * exp (a / 6) / (a / 6)) (2 * (a / 6)) := by
    refine FluxWeight.of_gaussian hg.aestronglyMeasurable zero_le_one (by positivity) ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (exp_pos _).le, one_mul, show 3 * (a / 6) = a / 2 by ring]
  refine ((landau_shift_integrable hw v p).norm.const_mul C).congr ?_
  filter_upwards with z
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ g (v-z) from (exp_pos _).le)]
  unfold g
  ring

/-- Shift one derivative from the coefficient onto the density without
any regularity assumption on the second derivative of the density. -/
theorem FluxWeight.landau_derivative_transfer (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (v p q : Velocity) :
    fderiv ℝ (fun x => landauQuadratic f x p) v q =
      landauQuadratic (fun w => fderiv ℝ f w q) v p := by
  let F (x z : Velocity) := landauKernel p z * f (x-z)
  let D (z : Velocity) := landauKernel p z • fderiv ℝ f (v-z)
  let Z (z : Velocity) := ‖landauKernel p z‖ * (B * exp a * exp (-(a / 2) * ‖v-z‖ ^ 2))
  have hi (x) : Integrable (F x) := landau_shift_integrable h x p
  have hm : AEStronglyMeasurable D volume := by
    have hk : Measurable (landauKernel p) := by
      have he : landauKernel p = fun z => (‖z‖ ^ 2 * ‖p‖ ^ 2 - ⟪z,p⟫_ℝ ^ 2) / ‖z‖ ^ 3 := by
        ext z; rw [landauKernel, coulomb_quadratic, cross_norm_sq]
      rw [he]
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
      ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const z)).const_mul (landauKernel p z)
    simpa [F, D, Function.comp_def] using he
  obtain ⟨hdint, he⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' zero_lt_one
    (fun x _ => (hi x).aestronglyMeasurable) (hi v) hm hlip
    (landau_shift_bound h.pos (B * exp a) v p) hdiff
  have heq : (fun x => ∫ z, F x z) = fun x => landauQuadratic f x p :=
    funext fun x => landau_shift_integral _ x p
  rw [heq] at he
  rw [he.fderiv, ContinuousLinearMap.integral_apply hdint]
  exact landau_shift_integral (fun w => fderiv ℝ f w q) v p

end FengWangKac
