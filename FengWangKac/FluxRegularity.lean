import FengWangKac.FluxSplit

/-!
# Continuous differentiability of the averaged collision flux

In the formula for the derivative, change variables to the relative
velocity. This fixes the only singular point as the observation velocity
varies. A local translation bound for the Gaussian supplies a common
integrable majorant for dominated convergence.
-/

noncomputable section

open MeasureTheory Real Metric Filter
open scoped InnerProductSpace Topology ContDiff

namespace FengWangKac

variable {f g : Velocity → ℝ} {G H K a : ℝ}

private def translatedDerivative (f g : Velocity → ℝ) (x z : Velocity) :=
  g (x-z) • fderiv ℝ (fun y => collisionFlux f y (x-z)) x

private def translatedEnvelope (a : ℝ) (v z : Velocity) :=
  exp a * exp (-(a / 2) * ‖v-z‖ ^ 2) + fluxSingularity z

private theorem translatedEnvelope_integrable (ha : 0 < a) (v : Velocity) :
    Integrable (translatedEnvelope a v) := by
  have hi := gaussian_integrable_velocity (half_pos ha)
  exact (((integrable_comp_sub_left _ v).mpr hi).const_mul (exp a)).add
    (integrable_inverse_square_ball 1)

private theorem translate_bound (ha : 0 < a) {v x : Velocity} (hx : ‖x-v‖ ≤ 1) (z : Velocity) :
    fluxEnvelope a x (x-z) ≤ translatedEnvelope a v z := by
  have h₁ : ‖v-z‖ ≤ ‖x-v‖ + ‖x-z‖ := by
    simpa [norm_sub_rev v x] using norm_sub_le_norm_sub_add_norm_sub v x z
  have h₂ : ‖v-z‖ ^ 2 ≤ 2 * (1 + ‖x-z‖ ^ 2) := by
    have h₃ := h₁.trans (add_le_add_right hx _)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₃ 2, sq_nonneg (‖x-z‖ - 1)]
  rw [fluxEnvelope, translatedEnvelope, sub_sub_cancel, ← exp_add]
  exact add_le_add (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h₂ ha.le])) le_rfl

private theorem translatedDerivative_continuous (hg : ContDiff ℝ 1 (logGradient f))
    (hc : Continuous g) (v : Velocity) {z : Velocity} (hz : 0 ≠ z) :
    ContinuousAt (fun x => translatedDerivative f g x z) v := by
  have hz' : v - (v-z) ≠ 0 := by rw [sub_sub_cancel]; exact hz.symm
  have hd : ContDiffAt ℝ 1 (Function.uncurry
      (fun x y => collisionFlux f y (x-z))) (v,v) := by
    have hx : ContDiffAt ℝ 1 (fun p : Velocity × Velocity => p.1 - z) (v,v) :=
      contDiffAt_fst.sub contDiffAt_const
    have hy : ContDiffAt ℝ 1 Prod.snd (v,v) := contDiffAt_snd
    have hu := hy.sub hx
    have hp := (hg.contDiffAt.comp (v,v) hy).sub (hg.contDiffAt.comp (v,v) hx)
    have hn := hu.norm ℝ hz'
    have h₀ := norm_ne_zero_iff.mpr hz'
    exact (hn.inv h₀).smul (hp.sub (((hu.inner ℝ hp).div (hn.pow 2) (pow_ne_zero _ h₀)).smul hu))
  have hd' := hd.fderiv (g := id) (m := 0) contDiffAt_id (by simp)
  exact (hc.comp (continuous_id.sub continuous_const)).continuousAt.smul hd'.continuousAt

namespace FluxBounds

private theorem weighted_derivative_bound (h : FluxBounds f G H) (hg : FluxWeight g K a)
    (x : Velocity) : ∀ᵐ w ∂volume, ‖g w • fderiv ℝ (fun y => collisionFlux f y w) x‖ ≤
      90 * H * K * bracket x * fluxEnvelope a x w := by
  filter_upwards [h.weighted_derivative_majorant hg x, ae_velocity_ne x] with w hw hne
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (h.flux_derivative_le hne) (norm_nonneg _)).trans (hw hne)

theorem weightedFlux_contDiff (h : FluxBounds f G H) (hg : FluxWeight g K a)
    (hc : Continuous g) (hd : ContDiff ℝ 1 (logGradient f)) :
    ContDiff ℝ 1 (weightedFlux f g) := by
  have he : fderiv ℝ (weightedFlux f g) = fun x => ∫ z, translatedDerivative f g x z := by
    funext x
    rw [(h.weighted_derivative hg x).2.fderiv]
    exact (integral_sub_left_eq_self
      (fun w => g w • fderiv ℝ (fun y => collisionFlux f y w) x) volume x).symm
  rw [contDiff_one_iff_fderiv, he, continuous_iff_continuousAt]
  refine ⟨h.weightedFlux_diff hg, fun v => ?_⟩
  apply continuousAt_of_dominated (F := translatedDerivative f g) _ _
    ((translatedEnvelope_integrable hg.pos v).const_mul (90 * H * K * (1 + bracket v)))
  · filter_upwards [ae_velocity_ne 0] with z hz
    exact translatedDerivative_continuous hd hc v hz
  · exact Eventually.of_forall fun x => ((integrable_comp_sub_left _ x).mpr
      (h.weighted_derivative hg x).1).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds v (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx' : ‖x-v‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hx'' := (bracket_le_dist_add x v).trans (add_le_add_right hx' _)
    have hH := h.hessian_nonneg
    have hK := hg.nonneg
    have hv := bracket_pos v
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (h.weighted_derivative_bound hg x)] with z hz
    exact hz.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx'' (by positivity))
      (translate_bound hg.pos hx' z) (fluxEnvelope_nonneg _ _ _) (by positivity))

theorem meanFlux_contDiff (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hc : Continuous f) (hd : ContDiff ℝ 1 (logGradient f)) :
    ContDiff ℝ 1 (meanFlux f) :=
  h.weightedFlux_contDiff hg hc hd

theorem smallMeanFlux_contDiff (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hc : Continuous f) (hd : ContDiff ℝ 1 (logGradient f)) (R : ℝ) :
    ContDiff ℝ 1 (smallMeanFlux f R) := by
  rw [smallMeanFlux_eq]
  exact ((fluxCutoff_smooth R).of_le (by simp)).smul
    (h.weightedFlux_contDiff (hg.body R) ((fluxCutoff_smooth R).continuous.mul hc) hd)

theorem largeMeanFlux_contDiff (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hc : Continuous f) (hd : ContDiff ℝ 1 (logGradient f)) (R : ℝ) :
    ContDiff ℝ 1 (largeMeanFlux f R) := by
  have hs := (h.meanFlux_contDiff hg hc hd).sub (h.smallMeanFlux_contDiff hg hc hd R)
  simp only [h.meanFlux_split hg R, Pi.add_apply, add_sub_cancel_left] at hs
  exact hs

end FluxBounds

end FengWangKac
