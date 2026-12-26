import FengWangKac.LandauDerivativeAnisotropicKernel

/-!
# Convolution estimates with anisotropic weights

Absorb a second factor of the bracket squared into the Gaussian before
applying the inverse-distance estimates. The constants are uniform in
all three velocities.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {K a : ℝ}

/-- The same majorant applies to a density carrying a second moment. -/
theorem FluxWeight.with_second_moment (h : FluxWeight f K a) :
    FluxWeight (fun w => f w * bracket w ^ 2) (K * exp (a / 3) / (a / 3)) (2 * (a / 3)) := by
  have ha := h.pos
  have hc : Continuous (fun w => bracket w ^ 2) := by
    simp only [bracket_sq]
    exact continuous_const.add (continuous_norm.pow 2)
  refine FluxWeight.of_gaussian (h.measurable.mul hc.aestronglyMeasurable) h.nonneg
    (by positivity) ?_
  filter_upwards [h.bound] with w hw
  rwa [norm_mul, Real.norm_of_nonneg (sq_nonneg _), show 3 * (a / 3) = a by ring]

/-- Anisotropic bound for the full quadratic form, including the radial
coefficient as a special case. -/
theorem landau_anisotropic_integral
    (h : FluxWeight (fun w => f w * bracket w ^ 2) K a) (v p : Velocity) :
    |landauQuadratic f v p| ≤
      2 * K * fluxEnvelopeMass a / bracket v ^ 3 * landauScale v p ^ 2 := by
  have hv := bracket_pos v
  let L := landauScale v p ^ 2 / bracket v ^ 2
  have hL : 0 ≤ L := by unfold L; positivity
  have he : ∀ᵐ w ∂volume, ‖landauKernel p (v-w) * f w‖ ≤
      (L * (2 * K / bracket v)) * fluxEnvelope a v w := by
    filter_upwards [ae_velocity_ne v, h.inverse_distance_bounds v] with w hne hw
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (landauKernel_anisotropic v w p hne)
      (norm_nonneg _)).trans ?_
    rw [mul_assoc L (2 * K / bracket v)]
    convert mul_le_mul_of_nonneg_left hw.1 hL using 1
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    unfold L
    ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((fluxEnvelope_integrable h.pos v).const_mul _) he).trans_eq ?_
  rw [integral_const_mul, integral_fluxEnvelope h.pos]
  unfold L
  ring

/-- A single directional estimate exhibits both radial improvement and
the extra cancellation of the cubic term. -/
theorem landau_anisotropic_derivative_integral
    {K₀ a₀ : ℝ} (h₀ : FluxWeight f K₀ a₀)
    (h : FluxWeight (fun w => f w * bracket w ^ 2) K a) (v p q : Velocity) :
    |fderiv ℝ (fun x => landauQuadratic f x p) v q| ≤
      4 * K * fluxEnvelopeMass a / bracket v ^ 4 * landauMixedScale v p q := by
  have hv := bracket_pos v
  let L := landauMixedScale v p q / bracket v ^ 2
  have hL : 0 ≤ L := div_nonneg (landauMixedScale_nonneg _ _ _) (sq_nonneg _)
  have he : ∀ᵐ w ∂volume, ‖f w * fderiv ℝ (landauKernel p) (v-w) q‖ ≤
      (L * (4 * K / bracket v ^ 2)) * fluxEnvelope a v w := by
    filter_upwards [ae_velocity_ne v, h.inverse_distance_bounds v] with w hne hw
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (landauKernel_derivative_anisotropic v w p q hne)
      (norm_nonneg _)).trans ?_
    rw [mul_assoc L]
    convert mul_le_mul_of_nonneg_left hw.2 hL using 1
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    unfold L
    ring
  rw [h₀.landau_fderiv_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((fluxEnvelope_integrable h.pos v).const_mul _) he).trans_eq ?_
  rw [integral_const_mul, integral_fluxEnvelope h.pos]
  unfold L
  ring

theorem landau_radial_derivative_integral
    {K₀ a₀ : ℝ} (h₀ : FluxWeight f K₀ a₀)
    (h : FluxWeight (fun w => f w * bracket w ^ 2) K a)
    (v e q : Velocity) (he : ‖e‖ = 1) (hve : cross v e = 0) :
    |fderiv ℝ (fun x => landauQuadratic f x e) v q| ≤
      64 * K * fluxEnvelopeMass a / bracket v ^ 3 * ‖q‖ := by
  have hv := bracket_pos v
  have hK := h.nonneg
  have hm := fluxEnvelopeMass_nonneg h.pos
  have hs : landauMixedScale v e q ≤ 16 * bracket v * ‖q‖ := by
    have hq := cross_le_product q e
    rw [he, mul_one] at hq
    rw [landauMixedScale, landauScale, he, hve, norm_zero]
    linarith only [mul_le_mul_of_nonneg_left hq hv.le,
      mul_le_mul_of_nonneg_right (bracket_ge_one v) (norm_nonneg q)]
  refine (landau_anisotropic_derivative_integral h₀ h v e q).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem landau_cubic_integral
    {K₀ a₀ : ℝ} (h₀ : FluxWeight f K₀ a₀)
    (h : FluxWeight (fun w => f w * bracket w ^ 2) K a) (v p : Velocity) :
    |fderiv ℝ (fun x => landauQuadratic f x p) v p| ≤
      96 * K * fluxEnvelopeMass a / bracket v ^ 4 * ‖p‖ * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) := by
  have hK := h.nonneg
  have hm := fluxEnvelopeMass_nonneg h.pos
  have hs : landauMixedScale v p p ≤ 24 * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) * ‖p‖ := by
    rw [landauMixedScale, cross_self_eq_zero, norm_zero]
    linarith only [mul_le_mul_of_nonneg_right (landauScale_sq v p) (norm_nonneg p)]
  refine (landau_anisotropic_derivative_integral h₀ h v p p).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_)
  ring

end FengWangKac
