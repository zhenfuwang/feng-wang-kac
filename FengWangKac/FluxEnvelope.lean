import FengWangKac.FluxDerivative
import FengWangKac.CollisionIntegrability
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Integrable bounds for mean fluxes

For Lemma 4.5 we dominate the difference quotients of the flux by a
Gaussian plus a translated integrable singularity. The mass of this bound
does not depend on the base velocity. The same estimate works for the
weighted density remaining after a cutoff.
-/

noncomputable section

open MeasureTheory Real Metric Set

namespace FengWangKac

def fluxSingularity : Velocity → ℝ :=
  (closedBall (0 : Velocity) 1).indicator (fun z => (‖z‖ ^ 2)⁻¹)

def fluxEnvelope (a : ℝ) (v w : Velocity) : ℝ :=
  exp (-a * ‖w‖ ^ 2) + fluxSingularity (v - w)

def fluxEnvelopeMass (a : ℝ) : ℝ :=
  (∫ w : Velocity, exp (-a * ‖w‖ ^ 2)) + ∫ w, fluxSingularity w

variable {f g : Velocity → ℝ} {G H K a : ℝ}

theorem gaussian_integrable_velocity (ha : 0 < a) :
    Integrable (fun w : Velocity => exp (-a * ‖w‖ ^ 2)) :=
  Integrable.of_integral_ne_zero
    ((GaussianFourier.integral_rexp_neg_mul_sq_norm ha).trans_ne (by positivity))

private theorem singular_integrable (v : Velocity) :
    Integrable (fun w => fluxSingularity (v - w)) :=
  (integrable_comp_sub_left fluxSingularity v).mpr (integrable_inverse_square_ball 1)

theorem fluxEnvelope_integrable (ha : 0 < a) (v : Velocity) :
    Integrable (fluxEnvelope a v) :=
  (gaussian_integrable_velocity ha).add (singular_integrable v)

theorem integral_fluxEnvelope (ha : 0 < a) (v : Velocity) :
    ∫ w, fluxEnvelope a v w = fluxEnvelopeMass a := by
  unfold fluxEnvelope fluxEnvelopeMass
  rw [integral_add (gaussian_integrable_velocity ha) (singular_integrable v),
    integral_sub_left_eq_self fluxSingularity]

theorem gaussian_le_fluxEnvelope (a : ℝ) (v w : Velocity) :
    exp (-a * ‖w‖ ^ 2) ≤ fluxEnvelope a v w :=
  le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _)

theorem fluxEnvelope_nonneg (a : ℝ) (v w : Velocity) : 0 ≤ fluxEnvelope a v w :=
  (exp_pos _).le.trans (gaussian_le_fluxEnvelope a v w)

theorem fluxEnvelopeMass_nonneg (ha : 0 < a) : 0 ≤ fluxEnvelopeMass a := by
  rw [← integral_fluxEnvelope ha 0]
  exact integral_nonneg (fluxEnvelope_nonneg _ _)

private theorem gaussian_le_dist_mul_envelope (ha : 0 < a) {v w : Velocity}
    (hne : v ≠ w) : exp (-a * ‖w‖ ^ 2) ≤ ‖v - w‖ * fluxEnvelope a v w := by
  rcases le_total ‖v - w‖ 1 with hd | hd
  · have h₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hs : v - w ∈ closedBall (0 : Velocity) 1 := by simpa using hd
    rw [fluxEnvelope, fluxSingularity, indicator_of_mem hs, mul_add]
    refine (exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖])).trans ?_
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  · exact (gaussian_le_fluxEnvelope a v w).trans
      (le_mul_of_one_le_left (fluxEnvelope_nonneg a v w) hd)

private theorem bracket_bound_aux (v w : Velocity) :
    bracket v ^ 2 + bracket w ^ 2 ≤
      bracket v * bracket w ^ 2 * (‖v - w‖ + 2) := by
  have ha := bracket_ge_one v
  have hb := bracket_ge_one w
  have hb' : bracket w ≤ bracket w ^ 2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left (bracket_le_dist_add v w) (bracket_pos v).le
  have h₂ := mul_le_mul_of_nonneg_left hb' (bracket_pos v).le
  have h₃ := mul_le_mul_of_nonneg_left ha (sq_nonneg (bracket w))
  have h₄ := mul_le_mul_of_nonneg_left (hb.trans hb')
    (mul_nonneg (bracket_pos v).le (norm_nonneg (v-w)))
  linarith only [h₁, h₂, h₃, h₄]

/-- A weighted Gaussian domination assumption on a possibly signed density. -/
structure FluxWeight (g : Velocity → ℝ) (K a : ℝ) : Prop where
  measurable : AEStronglyMeasurable g volume
  nonneg : 0 ≤ K
  pos : 0 < a
  bound : ∀ᵐ w ∂volume, ‖g w‖ * bracket w ^ 2 ≤ K * exp (-a * ‖w‖ ^ 2)

namespace FluxBounds

theorem weighted_flux_le (h : FluxBounds f G H) (hg : FluxWeight g K a) (v : Velocity) :
    ∀ᵐ w ∂volume, ‖g w • collisionFlux f v w‖ ≤
      (3 * G + 5 * H) * K * exp (-a * ‖w‖ ^ 2) := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  filter_upwards [hg.bound] with w hw
  rw [norm_smul]
  calc
    _ ≤ ‖g w‖ * ((3 * G + 5 * H) * bracket w ^ 2) :=
      mul_le_mul_of_nonneg_left (h.flux_right v w) (norm_nonneg _)
    _ = (3 * G + 5 * H) * (‖g w‖ * bracket w ^ 2) := by ring
    _ ≤ _ := by rw [mul_assoc (3 * G + 5 * H) K]; gcongr

theorem weighted_derivative_majorant (h : FluxBounds f G H) (hg : FluxWeight g K a)
    (v : Velocity) : ∀ᵐ w ∂volume, v ≠ w →
    ‖g w‖ * (30 * H * (bracket v ^ 2 + bracket w ^ 2) / ‖v - w‖) ≤
      90 * H * K * bracket v * fluxEnvelope a v w := by
  have hH := h.hessian_nonneg
  have hK := hg.nonneg
  have hv := bracket_pos v
  filter_upwards [hg.bound] with w hw hne
  rw [← mul_div_assoc, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  calc
    _ ≤ ‖g w‖ * (30 * H * (bracket v * bracket w ^ 2 * (‖v - w‖ + 2))) := by
      gcongr
      exact bracket_bound_aux v w
    _ = 30 * H * bracket v * (‖g w‖ * bracket w ^ 2) * (‖v - w‖ + 2) := by ring
    _ ≤ 30 * H * bracket v * (K * exp (-a * ‖w‖ ^ 2)) * (‖v - w‖ + 2) := by gcongr
    _ = 30 * H * bracket v * K * (exp (-a * ‖w‖ ^ 2) * (‖v - w‖ + 2)) := by ring
    _ ≤ 30 * H * bracket v * K * (3 * fluxEnvelope a v w * ‖v - w‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [gaussian_le_dist_mul_envelope hg.pos hne,
        mul_le_mul_of_nonneg_right (gaussian_le_fluxEnvelope a v w) (norm_nonneg (v-w))]
    _ = _ := by ring

end FluxBounds

end FengWangKac
