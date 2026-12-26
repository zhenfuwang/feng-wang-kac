import FengWangKac.HessianTrace
import FengWangKac.GaussianFloor

/-!
# A local Gaussian floor from a logarithmic Hessian estimate

An integrable Gaussian envelope and unit mass give a point w of uniformly
positive density on a fixed ball. The two Taylor estimates from w to v and
its reflection cancel the gradient at w. The envelope bounds the density
at the reflected point, giving a positive floor throughout the unit ball.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {A α H : ℝ}

private theorem density_upper_everywhere (hA : 0 < A) (hα : 0 < α)
    (hp : ∀ v, 0 < f v) (hu : ∀ᵐ v ∂volume, f v ≤ A * exp (-α * ‖v‖ ^ 2))
    (hd : Differentiable ℝ (logDensity f)) : ∀ v, f v ≤ A := by
  have hc : Continuous f := by
    have he : f = fun v => exp (logDensity f v) := funext fun v => (exp_log (hp v)).symm
    rw [he]
    exact continuous_exp.comp hd.continuous
  have he : (fun v => min (f v) A) =ᵐ[volume] f := by
    filter_upwards [hu] with v hv
    exact min_eq_left (hv.trans (mul_le_of_le_one_right hA.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _)))))
  have h := Measure.eq_of_ae_eq he (hc.min continuous_const) hc
  exact fun v => min_eq_left_iff.mp (congrFun h v)

/-- A symmetric Taylor bound removes all dependence on the score at the
center of the two increments. -/
theorem logDensity_reflection_bound (hH : 0 ≤ H)
    (hd : Differentiable ℝ (logDensity f)) (hg : Differentiable ℝ (logGradient f))
    (hb : ∀ v, ‖logHessian f v‖ ≤ H * bracket v ^ 2) (w d : Velocity) :
    2 * logDensity f w - 2 * (H * (1 + (‖w‖ + ‖d‖) ^ 2) * ‖d‖ ^ 2) ≤
      logDensity f (w + d) + logDensity f (w + -d) := by
  have h₁ := (abs_le.mp (logDensity_taylor hH hd hg hb w d)).1
  have h₂ := (abs_le.mp (logDensity_taylor hH hd hg hb w (-d))).1
  rw [inner_neg_right,norm_neg] at h₂
  linarith only [h₁,h₂]

/-- Uniform over all densities satisfying the same Gaussian upper bound,
unit mass, and weighted logarithmic Hessian bound. -/
theorem unitBall_floor_of_log_hessian (hA : 0 < A) (hα : 0 < α) (hH : 0 < H) :
    ∃ d > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ v, 0 < f v) →
      (∫ v, f v) = 1 → (∀ᵐ v ∂volume, f v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      Differentiable ℝ (logDensity f) → Differentiable ℝ (logGradient f) →
      (∀ v, ‖logHessian f v‖ ≤ H * bracket v ^ 2) → ∀ v, ‖v‖ ≤ 1 → d ≤ f v := by
  obtain ⟨R,hR,hw⟩ := density_point_of_envelope ((gaussian_integrable_velocity hα).const_mul A)
  let c := -log maxwellianScale - R ^ 2 / 2 - log 2
  let E := H * (1 + (R + (1 + R)) ^ 2) * (1 + R) ^ 2
  refine ⟨exp (2 * c - 2 * E - log A), exp_pos _, ?_⟩
  intro f hp hm hu hd hg hb v hv
  obtain ⟨w,hwr,hwf⟩ := hw f hm hu
  have hl : c ≤ logDensity f w := by
    have hlog := log_le_log (half_pos (maxwellian_pos w)) hwf
    rw [log_div (maxwellian_pos w).ne' (by norm_num), log_maxwellian] at hlog
    unfold c logDensity
    linarith only [hlog,pow_le_pow_left₀ (norm_nonneg w) hwr 2]
  let d := v - w
  have hdist : ‖d‖ ≤ 1 + R := (norm_sub_le _ _).trans (add_le_add hv hwr)
  have hE : H * (1 + (‖w‖ + ‖d‖) ^ 2) * ‖d‖ ^ 2 ≤ E := by
    unfold E
    gcongr
  have hupper : logDensity f (w + -d) ≤ log A :=
    log_le_log (hp _) (density_upper_everywhere hA hα hp hu hd _)
  have hpair := logDensity_reflection_bound hH.le hd hg hb w d
  rw [show w + d = v by unfold d; abel] at hpair
  rw [← Real.le_log_iff_exp_le (hp v)]
  change 2 * c - 2 * E - log A ≤ logDensity f v
  linarith only [hl,hE,hupper,hpair]

end FengWangKac
