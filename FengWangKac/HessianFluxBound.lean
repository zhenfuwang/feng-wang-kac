import FengWangKac.LandauSecondCancellation
import FengWangKac.LandauMassFlux

/-!
# Integrable particle flux from logarithmic curvature alone

The mean value estimate cancels the singularity of the Coulomb kernel.
The resulting bound involves the Hessian but no growth assumption on
the score. Two Gaussian moments pay for the polynomial factor.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

structure LogCurvature (f : Velocity → ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  diff : Differentiable ℝ (logGradient f)
  bound : ∀ v, ‖logHessian f v‖ ≤ H * bracket v ^ 2

namespace LogCurvature

variable {f : Velocity → ℝ} {H K a : ℝ}

theorem difference (h : LogCurvature f H) (v w : Velocity) :
    ‖logGradient f v - logGradient f w‖ ≤ H * (bracket v ^ 2 + bracket w ^ 2) * ‖v - w‖ := by
  let R := max ‖v‖ ‖w‖
  have hbound (x : Velocity) (hx : x ∈ Metric.closedBall (0 : Velocity) R) :
      ‖fderiv ℝ (logGradient f) x‖ ≤ H * (bracket v ^ 2 + bracket w ^ 2) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    apply (h.bound x).trans
    apply mul_le_mul_of_nonneg_left _ h.nonneg
    simp only [bracket_sq]
    rcases le_max_iff.mp hx with hle | hle <;>
      linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, sq_nonneg ‖v‖, sq_nonneg ‖w‖]
  exact (convex_closedBall (0 : Velocity) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.diff x) hbound (x := w) (y := v)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _)

theorem cubic (h : LogCurvature f H) (v : Velocity) :
    ‖logGradient f v‖ ≤ (‖logGradient f 0‖ + 2*H) * bracket v ^ 3 := by
  have hd := h.difference v 0
  rw [sub_zero, bracket_sq (0 : Velocity), norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero] at hd
  have he : H * (bracket v ^ 2 + 1) * ‖v‖ ≤ 2*H * bracket v ^ 3 := by
    have hH := h.nonneg
    have hv := bracket_pos v
    calc
      _ ≤ H * (bracket v ^ 2 + bracket v ^ 2) * bracket v :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (add_le_add_left (one_le_pow₀ (bracket_ge_one v)) _) hH)
          (norm_le_bracket _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  linarith only [hd, he, norm_le_norm_sub_add (logGradient f v) (logGradient f 0),
    mul_le_mul_of_nonneg_left (one_le_pow₀ (bracket_ge_one v) (n := 3))
      (norm_nonneg (logGradient f 0))]

theorem score_weight (h : LogCurvature f H) (hw : FluxWeight f K a) (p : Velocity) :
    ∃ M b, FluxWeight (fun w => ⟪logGradient f w,p⟫_ℝ * f w) M b := by
  have he := hw.with_second_moment.with_second_moment
  let D := (‖logGradient f 0‖ + 2*H) * ‖p‖
  have hD : 0 ≤ D := by have := h.nonneg; unfold D; positivity
  let M := K * exp (a / 3) / (a / 3) * exp (2 * (a / 3) / 3) / (2 * (a / 3) / 3)
  have hM : 0 ≤ M := he.nonneg
  refine ⟨D * M, _, ⟨(h.diff.continuous.inner continuous_const).aestronglyMeasurable.mul
    hw.measurable, mul_nonneg hD hM, he.pos, ?_⟩⟩
  filter_upwards [he.bound] with w hw'
  simp only [norm_mul, Real.norm_of_nonneg (sq_nonneg _)] at hw'
  have h₁ : ‖⟪logGradient f w,p⟫_ℝ‖ ≤ D * (bracket w ^ 2 * bracket w ^ 2) := by
    apply (norm_inner_le_norm _ _).trans
    refine (mul_le_mul_of_nonneg_right (h.cubic w) (norm_nonneg p)).trans ?_
    have h₂ := pow_le_pow_right₀ (bracket_ge_one w) (show 3 ≤ 2 + 2 by decide)
    rw [pow_add] at h₂
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left h₂ hD
  rw [norm_mul, mul_assoc D M]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) (sq_nonneg _)) ?_
  convert mul_le_mul_of_nonneg_left hw' hD using 1
  ring

theorem pair_bound (h : LogCurvature f H) (v w : Velocity) :
    ‖collisionFlux f v w‖ ≤ 2 * H * bracket v ^ 2 * bracket w ^ 2 := by
  have hv := one_le_pow₀ (bracket_ge_one v) (n := 2)
  have hw := one_le_pow₀ (bracket_ge_one w) (n := 2)
  have hH := h.nonneg
  by_cases hne : v = w
  · rw [hne, collisionFlux_self, norm_zero]
    positivity
  apply (norm_coulomb_le _ _).trans
  rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  apply (h.difference v w).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [show 2 * H * bracket v ^ 2 * bracket w ^ 2 =
      H * (2 * (bracket v ^ 2 * bracket w ^ 2)) by ring]
  apply mul_le_mul_of_nonneg_left _ hH
  nlinarith only [hv,hw,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw)]

theorem pair_majorant (h : LogCurvature f H) (hw : FluxWeight f K a) (v : Velocity) :
    ∀ᵐ w ∂volume, ‖f w • collisionFlux f v w‖ ≤
      (2 * H * bracket v ^ 2 * K) * exp (-a * ‖w‖ ^ 2) := by
  have hH := h.nonneg
  filter_upwards [hw.bound] with w hle
  rw [norm_smul, mul_assoc (2 * H * bracket v ^ 2)]
  apply (mul_le_mul_of_nonneg_left (h.pair_bound v w) (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

theorem pair_integrable (h : LogCurvature f H) (hw : FluxWeight f K a) (v : Velocity) :
    Integrable (fun w => f w • collisionFlux f v w) := by
  have hz : Continuous (fun w : Velocity => v - w) := continuous_const.sub continuous_id
  have hp : Continuous (fun w : Velocity => logGradient f v - logGradient f w) :=
    continuous_const.sub h.diff.continuous
  have hm : Measurable (collisionFlux f v) :=
    hz.norm.measurable.inv.smul (hp.measurable.sub
      (((hz.inner (𝕜 := ℝ) hp).measurable.div (hz.norm.measurable.pow_const 2)).smul hz.measurable))
  exact ((gaussian_integrable_velocity hw.pos).const_mul _).mono'
    (hw.measurable.smul hm.aestronglyMeasurable) (h.pair_majorant hw v)

def boundScale (H K a : ℝ) :=
  2 * H * K ^ 2 * (∫ w : Velocity, exp (-a * ‖w‖ ^ 2))

theorem mass_flux_bound (h : LogCurvature f H) (hw : FluxWeight f K a) :
    ∀ᵐ v ∂volume, ‖landauMassFlux f v‖ ≤ boundScale H K a * exp (-a * ‖v‖ ^ 2) := by
  have hH := h.nonneg
  have hK := hw.nonneg
  have he : 0 ≤ ∫ w : Velocity, exp (-a * ‖w‖ ^ 2) := integral_nonneg fun _ => (exp_pos _).le
  filter_upwards [hw.bound] with v hv
  rw [landauMassFlux, norm_smul]
  have hm := norm_integral_le_of_norm_le
    ((gaussian_integrable_velocity hw.pos).const_mul _) (h.pair_majorant hw v)
  rw [integral_const_mul] at hm
  refine (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans ?_
  unfold boundScale
  convert mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2 * H * K * (∫ w : Velocity, exp (-a * ‖w‖ ^ 2)) by positivity) using 1 <;> ring

end LogCurvature
end FengWangKac
