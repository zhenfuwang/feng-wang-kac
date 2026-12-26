import FengWangKac.FluxEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the mean collision flux

The flux need not extend continuously over the diagonal. Its derivative is
measurable there up to a null set by restricting the derivative in the two
velocity variables. Difference quotients have a common integrable bound by
the estimates of Lemma 4.4 and the translated majorant.
-/

noncomputable section

open MeasureTheory Real Metric
open scoped InnerProductSpace

namespace FengWangKac

/-- The collision flux averaged with an auxiliary density. -/
def weightedFlux (f g : Velocity → ℝ) (v : Velocity) : Velocity :=
  ∫ w, g w • collisionFlux f v w

variable {f g : Velocity → ℝ} {G H K a : ℝ}

theorem ae_velocity_ne (v : Velocity) : ∀ᵐ w ∂volume, v ≠ w := by
  rw [ae_iff]
  simp

namespace FluxBounds

theorem measurable_flux (h : FluxBounds f G H) (v : Velocity) :
    Measurable (collisionFlux f v) := by
  have hz : Continuous (fun w : Velocity => v - w) := continuous_const.sub continuous_id
  have hp : Continuous (fun w : Velocity => logGradient f v - logGradient f w) :=
    continuous_const.sub h.diff.continuous
  exact hz.norm.measurable.inv.smul (hp.measurable.sub
    (((hz.inner (𝕜 := ℝ) hp).measurable.div (hz.norm.measurable.pow_const 2)).smul hz.measurable))

theorem flux_integrable (h : FluxBounds f G H) (hg : Integrable g) (v : Velocity) :
    Integrable (fun w => g w • collisionFlux f v w) := by
  refine (hg.norm.mul_const ((3 * G + 5 * H) * bracket v ^ 2)).mono'
    (hg.aestronglyMeasurable.smul (h.measurable_flux v).aestronglyMeasurable) ?_
  filter_upwards with w
  rw [norm_smul, collisionFlux_swap f w v, norm_neg]
  exact mul_le_mul_of_nonneg_left (h.flux_right w v) (norm_nonneg _)

theorem differentiableAt_pair (h : FluxBounds f G H) {v w : Velocity} (hne : v ≠ w) :
    DifferentiableAt ℝ (Function.uncurry (collisionFlux f)) (v, w) := by
  have hx : DifferentiableAt ℝ Prod.fst (v,w) := differentiableAt_fst
  have hy : DifferentiableAt ℝ Prod.snd (v,w) := differentiableAt_snd
  have hz := hx.sub hy
  have hp := ((h.diff v).comp (v,w) hx).sub ((h.diff w).comp (v,w) hy)
  have hn := hz.norm ℝ (sub_ne_zero.mpr hne)
  have hn₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  exact (hn.inv hn₀).smul
    (hp.sub (((hz.inner ℝ hp).mul ((hn.fun_pow 2).inv (pow_ne_zero 2 hn₀))).smul hz))

theorem measurable_partial (h : FluxBounds f G H) (v : Velocity) :
    AEStronglyMeasurable (fun w => fderiv ℝ (fun x => collisionFlux f x w) v) volume := by
  let D := fderiv ℝ (Function.uncurry (collisionFlux f))
  let i := ContinuousLinearMap.inl ℝ Velocity Velocity
  let P := fun L : (Velocity × Velocity) →L[ℝ] Velocity => L.comp i
  have hD : Measurable (fun w : Velocity => D (v, w)) :=
    (measurable_fderiv ℝ _).comp (measurable_const.prodMk measurable_id)
  have hP : Continuous P := continuous_id.clm_comp continuous_const
  refine (hP.measurable.comp hD).aestronglyMeasurable.congr ?_
  filter_upwards [ae_velocity_ne v] with w hw
  have hi : HasFDerivAt (fun x : Velocity => (x,w)) i v :=
    (hasFDerivAt_id v).prodMk (hasFDerivAt_const w v)
  exact (((h.differentiableAt_pair hw).hasFDerivAt.comp v hi).fderiv).symm

theorem weighted_integrable (h : FluxBounds f G H) (hg : FluxWeight g K a) (v : Velocity) :
    Integrable (fun w => g w • collisionFlux f v w) :=
  ((gaussian_integrable_velocity hg.pos).const_mul ((3 * G + 5 * H) * K)).mono'
    (hg.measurable.smul (h.measurable_flux v).aestronglyMeasurable) (h.weighted_flux_le hg v)

/-- The precise differentiation formula, including integrability of the derivative. -/
theorem weighted_derivative (h : FluxBounds f G H) (hg : FluxWeight g K a) (v : Velocity) :
    Integrable (fun w => g w • fderiv ℝ (fun x => collisionFlux f x w) v) ∧
    HasFDerivAt (weightedFlux f g)
      (∫ w, g w • fderiv ℝ (fun x => collisionFlux f x w) v) v := by
  refine hasFDerivAt_integral_of_dominated_loc_of_lip' (F := fun v w => g w • collisionFlux f v w)
    (show (0 : ℝ) < 1 from one_pos) (fun x _ => (h.weighted_integrable hg x).aestronglyMeasurable)
    (h.weighted_integrable hg v) (hg.measurable.smul (h.measurable_partial v)) ?_
    ((fluxEnvelope_integrable hg.pos v).const_mul (90 * H * K * bracket v)) ?_
  · filter_upwards [h.weighted_derivative_majorant hg v, ae_velocity_ne v] with w hw hne x hx
    have hx' : ‖x - v‖ ≤ 1 := by rw [mem_ball, dist_eq_norm] at hx; exact hx.le
    rw [← smul_sub, norm_smul]
    refine (mul_le_mul_of_nonneg_left (h.flux_difference_le hne hx') (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw hne) (norm_nonneg _)
  · filter_upwards [ae_velocity_ne v] with w hw
    exact (h.differentiableAt_flux hw).hasFDerivAt.const_smul (g w)

theorem weighted_norm (h : FluxBounds f G H) (hg : FluxWeight g K a) (v : Velocity) :
    ‖weightedFlux f g v‖ ≤ (3 * G + 5 * H) * K * fluxEnvelopeMass a := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hK := hg.nonneg
  rw [← integral_fluxEnvelope hg.pos v, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((fluxEnvelope_integrable hg.pos v).const_mul _)
  filter_upwards [h.weighted_flux_le hg v] with w hw
  exact hw.trans (mul_le_mul_of_nonneg_left (gaussian_le_fluxEnvelope a v w) (by positivity))

theorem weighted_derivative_norm (h : FluxBounds f G H) (hg : FluxWeight g K a) (v : Velocity) :
    ‖fderiv ℝ (weightedFlux f g) v‖ ≤ 90 * H * K * bracket v * fluxEnvelopeMass a := by
  rw [(h.weighted_derivative hg v).2.fderiv,
    ← integral_fluxEnvelope hg.pos v, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((fluxEnvelope_integrable hg.pos v).const_mul _)
  filter_upwards [h.weighted_derivative_majorant hg v, ae_velocity_ne v] with w hw hne
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (h.flux_derivative_le hne) (norm_nonneg _)).trans (hw hne)

end FluxBounds

end FengWangKac
