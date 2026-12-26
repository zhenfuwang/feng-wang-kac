import FengWangKac.LandauDerivativeLimit
import FengWangKac.LandauDerivativeKernel

/-!
# Spatial derivative of the convolved Landau matrix

Lemma 2.1(3) uses an inverse-square bound for the spatial derivative.
We prove differentiability of each quadratic form for measurable densities
with Gaussian decay and represent the derivative by an absolutely
convergent integral.
-/

noncomputable section

open MeasureTheory Real Filter
open scoped InnerProductSpace Topology

namespace FengWangKac

variable {f : Velocity → ℝ} {K a : ℝ}

theorem FluxWeight.landau_hasFDerivAt (h : FluxWeight f K a) (v p : Velocity) :
    HasFDerivAt (fun x => landauQuadratic f x p)
      (∫ w, landauIntegrandDerivative f v p w) v := by
  refine hasFDerivAt_integral_moving_bound (fun x w => landauKernel p (x-w) * f w)
    (fun x w => 20 * K * ‖p‖ ^ 2 * (fluxEnvelope a x w + fluxEnvelope a v w))
    (landauIntegrandDerivative f v p) v (fun x => h.landau_integrable x p)
    (h.landau_derivative_integrable v p) (ae_landauIntegrandDerivative f v p)
    ?_ ?_ ?_ (h.landau_difference v p) ?_
  · exact fun x => ((fluxEnvelope_integrable h.pos x).add
      (fluxEnvelope_integrable h.pos v)).const_mul _
  · intro x
    have hi := fluxEnvelope_integrable h.pos
    rw [integral_const_mul, integral_const_mul, integral_add (hi x) (hi v),
      integral_add (hi v) (hi v), integral_fluxEnvelope h.pos x, integral_fluxEnvelope h.pos v]
  · intro x
    filter_upwards with w
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.nonneg) (sq_nonneg _))
      (add_nonneg (fluxEnvelope_nonneg _ _ _) (fluxEnvelope_nonneg _ _ _))
  · exact (ae_continuousAt_fluxEnvelope a v).mono fun w hw =>
      continuousAt_const.mul (hw.add continuousAt_const)

theorem FluxWeight.landau_fderiv_apply (h : FluxWeight f K a) (v p q : Velocity) :
    fderiv ℝ (fun x => landauQuadratic f x p) v q =
      ∫ w, f w * (fderiv ℝ (landauKernel p) (v - w)) q := by
  rw [(h.landau_hasFDerivAt v p).fderiv,
    ContinuousLinearMap.integral_apply (h.landau_derivative_integrable v p)]
  rfl

theorem FluxWeight.landau_derivative_upper (h : FluxWeight f K a) (v p : Velocity) :
    ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤
      40 * K * fluxEnvelopeMass a / bracket v ^ 2 * ‖p‖ ^ 2 := by
  rw [(h.landau_hasFDerivAt v p).fderiv]
  refine (norm_integral_le_of_norm_le ((fluxEnvelope_integrable h.pos v).const_mul _)
    (h.landau_derivative_majorant v p)).trans_eq ?_
  rw [integral_const_mul, integral_fluxEnvelope h.pos]
  ring

/-- Lemma 2.1(3), spatial derivative estimate in quadratic form. -/
theorem landau_derivative_upper (A α : ℝ) (hA : 0 < A) (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ f : Velocity → ℝ, AEStronglyMeasurable f volume →
      (∀ v, 0 ≤ f v) → (∀ᵐ v ∂volume, f v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      ∀ v p, DifferentiableAt ℝ (fun x => landauQuadratic f x p) v ∧
        ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ C / bracket v ^ 2 * ‖p‖ ^ 2 := by
  have ha : 0 < α / 3 := by positivity
  have hp := fluxEnvelopeMass_nonneg (show 0 < 2 * (α / 3) by positivity)
  refine ⟨40 * (A * exp (α / 3) / (α / 3)) * fluxEnvelopeMass (2 * (α / 3)) + 1,
    by positivity, ?_⟩
  intro f hm hn hu v p
  have h : FluxWeight f (A * exp (α / 3) / (α / 3)) (2 * (α / 3)) := by
    refine FluxWeight.of_gaussian hm hA.le ha ?_
    filter_upwards [hu] with w hw
    rwa [Real.norm_of_nonneg (hn w), show 3 * (α / 3) = α by ring]
  exact ⟨(h.landau_hasFDerivAt v p).differentiableAt, (h.landau_derivative_upper v p).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) (sq_nonneg _))⟩

end FengWangKac
