import FengWangKac.Relaxation
import FengWangKac.LandauMassFlux

/-!
# Symmetrization of Landau entropy production

The gradient of the entropy variable relative to the Maxwellian differs
from the ordinary score by the velocity. The Coulomb kernel annihilates
the difference of these extra terms. Fubini's theorem then identifies
the pair dissipation with the integral against the physical flux.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {G H l L c M : ℝ}

/-- First variation of the entropy relative to the normalized Maxwellian. -/
def landauEntropyVariable (f : Velocity → ℝ) (v : Velocity) :=
  1 + log (f v / maxwellian v)

private theorem relative_log_derivative (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (v : Velocity) : HasFDerivAt (logDensity (fun w => f w / maxwellian w))
      (fderiv ℝ (logDensity f) v + innerSL ℝ v) v := by
  have hd' : Differentiable ℝ (logDensity f) := hd.log fun w => (hp w).ne'
  have he : logDensity (fun w => f w / maxwellian w) =
      fun w => (logDensity f w + log maxwellianScale) + (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    funext w
    rw [logDensity, logDensity, log_div (hp w).ne' (maxwellian_pos w).ne', log_maxwellian]
    ring
  have hn : HasFDerivAt (fun w : Velocity => (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ v) v := by
    convert (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    module
  rw [he]
  exact ((hd' v).hasFDerivAt.add_const _).add hn

theorem logGradient_maxwellian_ratio (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (v : Velocity) :
    logGradient (fun w => f w / maxwellian w) v = logGradient f v + v := by
  apply ext_inner_right ℝ
  intro w
  simp only [logGradient, gradient, inner_add_left, toDual_symm_apply,
    (relative_log_derivative hd hp v).fderiv, ContinuousLinearMap.add_apply]
  rfl

theorem landauEntropyVariable_diff (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) :
    Differentiable ℝ (landauEntropyVariable f) :=
  fun v => ((relative_log_derivative hd hp v).const_add 1).differentiableAt

theorem gradient_landauEntropyVariable (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (v : Velocity) :
    gradient (landauEntropyVariable f) v = logGradient f v + v := by
  rw [← logGradient_maxwellian_ratio hd hp]
  have he : HasFDerivAt (landauEntropyVariable f)
      (fderiv ℝ (logDensity f) v + innerSL ℝ v) v :=
    (relative_log_derivative hd hp v).const_add 1
  rw [logGradient, gradient, gradient, he.fderiv, (relative_log_derivative hd hp v).fderiv]

theorem FluxBounds.relative_score_bound (h : FluxBounds f G H) (v : Velocity) :
    ‖logGradient f v + v‖ ≤ (G + 1) * bracket v ^ 2 := by
  refine (norm_add_le _ _).trans ((add_le_add (h.gradient v) (norm_le_bracket v)).trans ?_)
  rw [add_mul, one_mul]
  have hs := le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0 : ℕ))
  exact add_le_add (mul_le_mul_of_nonneg_left hs h.gradient_nonneg) hs

private def directedProduction (f : Velocity → ℝ) (p : Velocity × Velocity) : ℝ :=
  ⟪logGradient f p.1 + p.1, collisionFlux f p.1 p.2⟫_ℝ * f p.1 * f p.2

private theorem production_split (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) :
    landauDissipationDensity f = fun p => directedProduction f p + directedProduction f p.swap := by
  have hc (z p : Velocity) : coulomb z (p + z) = coulomb z p := by
    have ha : coulomb z (p + z) = coulomb z p + coulomb z z := by
      simp only [coulomb, inner_add_right, add_div, add_smul]
      module
    rw [ha, coulomb_radial, add_zero]
  funext p
  rcases p with ⟨v,w⟩
  simp only [landauDissipationDensity, logGradient_maxwellian_ratio hd hp, directedProduction,
    Prod.swap_prod_mk]
  have he : coulomb (v - w) (logGradient f v + v - (logGradient f w + w)) =
      collisionFlux f v w := by rw [add_sub_add_comm, hc, collisionFlux]
  rw [he, inner_sub_left, collisionFlux_swap f v w, inner_neg_right]
  ring

theorem FluxBounds.measurable_collisionFlux_pair (h : FluxBounds f G H) :
    Measurable (Function.uncurry (collisionFlux f)) := by
  have hz : Continuous (fun z : Velocity × Velocity => z.1 - z.2) :=
    continuous_fst.sub continuous_snd
  have hp : Continuous (fun z : Velocity × Velocity => logGradient f z.1 - logGradient f z.2) :=
    (h.diff.continuous.comp continuous_fst).sub (h.diff.continuous.comp continuous_snd)
  exact hz.norm.measurable.inv.smul (hp.measurable.sub
    (((hz.inner (𝕜 := ℝ) hp).measurable.div (hz.norm.measurable.pow_const 2)).smul hz.measurable))

private theorem integrable_directed (h : FluxBounds f G H) (hd : Continuous f)
    (e : ExponentialEnergy f c M) :
    Integrable (directedProduction f) (volume.prod volume) := by
  have hm : Measurable (fun z : Velocity × Velocity =>
      ⟪logGradient f z.1 + z.1, collisionFlux f z.1 z.2⟫_ℝ) :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
      Continuous (fun z : Velocity × Velocity => ⟪z.1, z.2⟫_ℝ)).measurable.comp
      (((h.diff.continuous.add continuous_id).measurable.comp measurable_fst).prodMk
        h.measurable_collisionFlux_pair)
  have hi := e.second_moment.1.norm
  have hc := (hm.mul (hd.measurable.comp measurable_fst)).mul (hd.measurable.comp measurable_snd)
  refine ((hi.mul_prod hi).const_mul ((G + 1) * (3 * G + 5 * H))).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with p
  have hx := h.gradient_nonneg
  have hb := (abs_real_inner_le_norm (logGradient f p.1 + p.1) (collisionFlux f p.1 p.2)).trans
    (mul_le_mul (h.relative_score_bound _) (h.flux_right p.1 p.2) (norm_nonneg _) (by positivity))
  simp only [directedProduction, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  rw [Real.norm_eq_abs (⟪_,_⟫_ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg (f p.1)))
    (norm_nonneg (f p.2))).trans_eq ?_
  ring

/-- The symmetrized pair integral is finite and equals the one-particle
score pairing, with the two orders accounting for the factor of two. -/
theorem FluxBounds.landau_production (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (e : ExponentialEnergy f c M) :
    Integrable (landauDissipationDensity f) ∧
    Integrable (fun v => ⟪logGradient f v + v, landauMassFlux f v⟫_ℝ) ∧
    landauEntropyDissipation f =
      ∫ v, ⟪logGradient f v + v, landauMassFlux f v⟫_ℝ := by
  have hi := integrable_directed h hd.continuous e
  have he (v : Velocity) :
      (∫ w, directedProduction f (v,w)) = ⟪logGradient f v + v, landauMassFlux f v⟫_ℝ := by
    have hj : ⟪logGradient f v + v, meanFlux f v⟫_ℝ =
        ∫ w, ⟪logGradient f v + v, f w • collisionFlux f v w⟫_ℝ :=
      ((innerSL ℝ _).integral_comp_comm (h.flux_integrable e.density_integrable v)).symm
    rw [landauMassFlux, real_inner_smul_right, hj, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [directedProduction, real_inner_smul_right]
    ring
  rw [landauEntropyDissipation, production_split hd hp]
  refine ⟨hi.add hi.swap, hi.integral_prod_left.congr (ae_of_all _ he), ?_⟩
  have hi' : Integrable (fun p => directedProduction f p.swap) (volume.prod volume) := hi.swap
  rw [Measure.volume_eq_prod, integral_add hi hi', integral_prod_swap,
    integral_prod _ hi]
  simp_rw [he]
  ring

end FengWangKac
