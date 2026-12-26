import FengWangKac.FluxSplit

/-!
# Radial components of averaged fluxes

The identity from Lemma 4.6 that moves the radial factor to the integration
variable applies both to the vector field and to the difference quotients
of its radial component.
-/

noncomputable section

open MeasureTheory Real Metric Filter
open scoped InnerProductSpace Topology

namespace FengWangKac

variable {f g : Velocity → ℝ} {G H K L a : ℝ}

def radialWeight (g : Velocity → ℝ) (w : Velocity) := ‖w‖ * g w

def radialFlux (f g : Velocity → ℝ) (v : Velocity) := ⟪v, weightedFlux f g v⟫_ℝ

theorem FluxWeight.radial (hg : FluxWeight g K (2 * a)) :
    FluxWeight (radialWeight g) (K * (1 + 1 / a)) a := by
  have ha := hg.reduced.pos
  have hK := hg.nonneg
  refine ⟨continuous_norm.aestronglyMeasurable.mul hg.measurable, by positivity, ha, ?_⟩
  filter_upwards [hg.bound] with w hw
  have haux : ‖w‖ ≤ (1 + 1 / a) * exp (a * ‖w‖ ^ 2) := by
    have he : ‖w‖ ^ 2 ≤ 1 / a * exp (a * ‖w‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith [add_one_le_exp (a * ‖w‖ ^ 2)]
    rw [add_mul]
    nlinarith [one_le_exp_iff.mpr (show 0 ≤ a * ‖w‖ ^ 2 by positivity),
      sq_nonneg (‖w‖ - 1 / 2)]
  rw [radialWeight, norm_mul, norm_norm, mul_assoc]
  refine (mul_le_mul haux hw (by positivity) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, show a * ‖w‖ ^ 2 + -(2 * a) * ‖w‖ ^ 2 =
    -a * ‖w‖ ^ 2 by ring]
  ring

namespace FluxBounds

private theorem radial_integral (h : FluxBounds f G H) (hg : FluxWeight g K a) (v : Velocity) :
    radialFlux f g v = ∫ w, ⟪v, g w • collisionFlux f v w⟫_ℝ :=
  ((innerSL ℝ v).integral_comp_comm (h.weighted_integrable hg v)).symm

private theorem radial_integrable (h : FluxBounds f G H) (hg : FluxWeight g K a) (v : Velocity) :
    Integrable (fun w => ⟪v, g w • collisionFlux f v w⟫_ℝ) :=
  (innerSL ℝ v).integrable_comp (h.weighted_integrable hg v)

theorem radialFlux_diff (h : FluxBounds f G H) (hg : FluxWeight g K a) :
    Differentiable ℝ (radialFlux f g) :=
  differentiable_id.inner ℝ (h.weightedFlux_diff hg)

theorem radialFlux_norm (h : FluxBounds f G H) (hg : FluxWeight g K a)
    (hr : FluxWeight (radialWeight g) L a) (v : Velocity) :
    ‖radialFlux f g v‖ ≤ (3 * G + 5 * H) * L * fluxEnvelopeMass a := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hL := hr.nonneg
  rw [h.radial_integral hg, ← integral_fluxEnvelope hg.pos v, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((fluxEnvelope_integrable hg.pos v).const_mul _)
  filter_upwards [h.weighted_flux_le hr v] with w hw
  rw [real_inner_smul_right, collisionFlux_radial f v w, ← real_inner_smul_right]
  refine (norm_inner_le_norm _ _).trans (le_trans ?_ (hw.trans
    (mul_le_mul_of_nonneg_left (gaussian_le_fluxEnvelope a v w) (by positivity))))
  rw [radialWeight, mul_smul, norm_smul ‖w‖, norm_norm]

theorem radialFlux_derivative_norm (h : FluxBounds f G H) (hg : FluxWeight g K a)
    (hr : FluxWeight (radialWeight g) L a) (v : Velocity) :
    ‖fderiv ℝ (radialFlux f g) v‖ ≤ 90 * H * L * bracket v * fluxEnvelopeMass a := by
  have hH := h.hessian_nonneg
  have hL := hr.nonneg
  have hv := bracket_pos v
  have hm := fluxEnvelopeMass_nonneg hg.pos
  apply (h.radialFlux_diff hg v).hasFDerivAt.le_of_lip' (by positivity)
  filter_upwards [closedBall_mem_nhds v (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hd : ‖x - v‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hx
  rw [h.radial_integral hg, h.radial_integral hg,
    ← integral_sub (h.radial_integrable hg x) (h.radial_integrable hg v),
    ← integral_fluxEnvelope hg.pos v, ← integral_const_mul, ← integral_mul_const]
  apply norm_integral_le_of_norm_le
    (((fluxEnvelope_integrable hg.pos v).const_mul _).mul_const _)
  filter_upwards [h.weighted_derivative_majorant hr v, ae_velocity_ne v] with w hw hne
  rw [real_inner_smul_right, collisionFlux_radial f x w, real_inner_smul_right,
    collisionFlux_radial f v w, ← mul_sub, ← inner_sub_right, ← real_inner_smul_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul, ← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (h.flux_difference_le hne hd) (by positivity))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [radialWeight, norm_mul, norm_norm] using hw hne

end FluxBounds

end FengWangKac
