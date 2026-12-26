import FengWangKac.LandauMomentsPair

/-!
# Integration by parts for the Landau moments

Quadratic growth of a test and its gradient is compatible with the Gaussian
bounds on the physical flux and its spatial derivative. This gives an
integrable dominating function and proves that the tested divergence has
zero spatial integral for each collision invariant.
-/

noncomputable section

open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.LandauMoment

variable {f ψ : Velocity → ℝ} {B G H K a l L : ℝ}

/-- Integration of the full divergence of a moment times the physical flux. -/
private theorem flux_integral (h : LandauMoment ψ B) (hf : FluxBounds f G H)
    (hw : FluxWeight f K a) (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) :
    Integrable (velocityDivergence (fun v => ψ v • landauMassFlux f v)) ∧
    (∫ v, velocityDivergence (fun w => ψ w • landauMassFlux f w) v) = 0 := by
  let D := K * ((3 * G + 5 * H) * K * fluxEnvelopeMass a)
  let Y := landauMassFlux f
  have hy : Differentiable ℝ Y := hf.massFlux_diff hw hd
  have hz : Differentiable ℝ (fun v => ψ v • Y v) := h.diff.smul hy
  have hB := h.nonneg
  refine integral_velocityDivergence hz ?_ ?_
  · refine (integrable_entropyEnvelope hw.pos B D).mono' hz.continuous.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_smul]
    exact mul_le_mul (h.growth v) (hf.massFlux_bound hw hd.continuous v)
      (norm_nonneg _) (mul_nonneg hB (sq_nonneg _))
  · refine ((integrable_entropyEnvelope hw.pos B (massFluxScale G H K a)).add
      (integrable_entropyEnvelope hw.pos B D)).mono'
      (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards with v
    have hx : ‖fderiv ℝ ψ v‖ ≤ B * bracket v ^ 2 := by
      have hx' : ‖gradient ψ v‖ = ‖fderiv ℝ ψ v‖ := (toDual ℝ Velocity).symm.norm_map _
      rw [← hx']
      exact h.slope v
    rw [norm_norm, fderiv_fun_smul (h.diff v) (hy v)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add
      (mul_le_mul (h.growth v) (hf.massFlux_derivative_bound hw hd hp v)
        (norm_nonneg _) (by positivity))
      (mul_le_mul hx (hf.massFlux_bound hw hd.continuous v) (norm_nonneg _) (by positivity))

/-- The spatial integral of the time derivative of the tested density vanishes. -/
theorem divergence_zero (h : LandauMoment ψ B) (hf : FluxBounds f G H)
    (hl : 0 < l) (hL : 0 < L) (hg : GaussianProfile l L f) (hd : Differentiable ℝ f) :
    Integrable (fun v => ψ v * velocityDivergence (landauMassFlux f) v) ∧
      (∫ v, ψ v * velocityDivergence (landauMassFlux f) v) = 0 := by
  have hw := hg.fluxWeight hl hL
  obtain ⟨hi,hz⟩ := h.flux_integral hf hw hd hg.pos
  obtain ⟨ip,hp⟩ := h.pairing_zero hf hd.continuous (hg.exponentialEnergy hl hL)
  have hy := hf.massFlux_diff hw hd
  have heq : (fun v => velocityDivergence (fun w => ψ w • landauMassFlux f w) v -
      ⟪gradient ψ v,landauMassFlux f v⟫_ℝ) =
      fun v => ψ v * velocityDivergence (landauMassFlux f) v := by
    funext v
    rw [velocityDivergence_smul (h.diff v) (hy v),add_sub_cancel_right]
  rw [← heq,integral_sub hi ip,hz,hp,sub_zero]
  exact ⟨hi.sub ip,rfl⟩

/-- A common bound for differentiating the moment integral. -/
theorem rate_bound (h : LandauMoment ψ B) (hf : FluxBounds f G H)
    (hw : FluxWeight f K a) (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) (v : Velocity) :
    ‖ψ v * velocityDivergence (landauMassFlux f) v‖ ≤
      entropyEnvelope B (3 * massFluxScale G H K a) a v := by
  rw [norm_mul,entropyEnvelope]
  have hx := h.growth v
  refine mul_le_mul hx ?_ (norm_nonneg _) ((norm_nonneg _).trans hx)
  rw [Real.norm_eq_abs,mul_assoc]
  exact (velocityDivergence_le (hf.massFlux_diff hw hd v)).trans
    (mul_le_mul_of_nonneg_left (hf.massFlux_derivative_bound hw hd hp v) (by norm_num))

end FengWangKac.LandauMoment
