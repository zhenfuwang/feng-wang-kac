import FengWangKac.LandauEntropyPair
import FengWangKac.FluxRewriteMean

/-!
# Integration by parts for the classical Landau entropy

We integrate the divergence of the physical flux multiplied by the
entropy variable. The Gaussian bounds give integrability of the product
and its derivative. They also control the entropy derivative by the same
integrable function at every positive time.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {G H l L K a : ℝ}

def landauEntropyVariableBound (l L : ℝ) :=
  2 + logProfileBound l L + |log maxwellianScale|

theorem GaussianProfile.entropyVariable_bound (hf : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) (hd : Differentiable ℝ f) (v : Velocity) :
    ‖landauEntropyVariable f v‖ ≤ landauEntropyVariableBound l L * bracket v ^ 2 := by
  let X := fun w => ‖landauEntropyVariable f w‖
  let Y := fun w => landauEntropyVariableBound l L * bracket w ^ 2
  have hx : Continuous X := (landauEntropyVariable_diff hd hf.pos).continuous.norm
  have hy : Continuous Y := by simp only [Y, bracket_sq]; fun_prop
  have hm : (fun w => min (X w) (Y w)) =ᵐ[volume] X := by
    filter_upwards [hf.abs_log_le hl hL] with w hw
    refine min_eq_left ?_
    unfold X Y landauEntropyVariable landauEntropyVariableBound
    rw [Real.norm_eq_abs, log_div (hf.pos w).ne' (maxwellian_pos w).ne', log_maxwellian]
    rw [bracket_sq, abs_le] at hw ⊢
    constructor <;> linarith only [hw.1, hw.2, le_abs_self (log maxwellianScale),
      neg_le_abs (log maxwellianScale), sq_nonneg ‖w‖,
      mul_nonneg (abs_nonneg (log maxwellianScale)) (sq_nonneg ‖w‖)]
  exact min_eq_left_iff.mp (congrFun (Measure.eq_of_ae_eq hm (hx.min hy) hx) v)

/-- Envelope for a quadratic factor times a Gaussian. -/
def entropyEnvelope (B D a : ℝ) (v : Velocity) :=
  B * bracket v ^ 2 * (D * exp (-a * ‖v‖ ^ 2))

theorem integrable_entropyEnvelope (ha : 0 < a) (B D : ℝ) :
    Integrable (entropyEnvelope B D a) := by
  let g := fun v : Velocity => exp (-a * ‖v‖ ^ 2)
  have hg : Integrable g := gaussian_integrable_velocity ha
  have hw := FluxWeight.of_gaussian hg.aestronglyMeasurable zero_le_one
    (by positivity : 0 < a / 3) (ae_of_all _ fun w => by
      rw [show 3 * (a / 3) = a by ring, one_mul, Real.norm_of_nonneg (exp_pos _).le])
  have hi : Integrable (fun v => ‖g v‖ * bracket v ^ 2) := by
    refine ((gaussian_integrable_velocity hw.pos).const_mul (1 * exp (a / 3) / (a / 3))).mono' ?_ ?_
    · have hb : Continuous (fun v => bracket v ^ 2) := by simp only [bracket_sq]; fun_prop
      exact hg.norm.aestronglyMeasurable.mul hb.aestronglyMeasurable
    · filter_upwards [hw.bound] with v hv
      rw [Real.norm_of_nonneg (by positivity)]
      exact hv
  refine (hi.const_mul (B * D)).congr ?_
  filter_upwards with v
  unfold g entropyEnvelope
  rw [Real.norm_of_nonneg (exp_pos _).le]
  ring

theorem FluxBounds.massFlux_bound (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hc : Continuous f) (v : Velocity) :
    ‖landauMassFlux f v‖ ≤
      K * ((3 * G + 5 * H) * K * fluxEnvelopeMass a) * exp (-a * ‖v‖ ^ 2) := by
  have hv := (le_mul_of_one_le_right (norm_nonneg (f v))
    (show 1 ≤ bracket v ^ 2 by rw [bracket_sq]; simp)).trans (hg.pointwise_bound hc v)
  rw [landauMassFlux, norm_smul, mul_right_comm K]
  exact mul_le_mul hv (h.weighted_norm hg v) (norm_nonneg _) (mul_nonneg hg.nonneg (exp_pos _).le)

theorem FluxBounds.entropyFlux_integral (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hf : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L) (hd : Differentiable ℝ f) :
    Integrable (velocityDivergence (fun v => landauEntropyVariable f v • landauMassFlux f v)) ∧
    (∫ v, velocityDivergence (fun w => landauEntropyVariable f w • landauMassFlux f w) v) = 0 := by
  let B := landauEntropyVariableBound l L
  let D := K * ((3 * G + 5 * H) * K * fluxEnvelopeMass a)
  let X := landauEntropyVariable f
  let Y := landauMassFlux f
  have hx : Differentiable ℝ X := landauEntropyVariable_diff hd hf.pos
  have hy : Differentiable ℝ Y := h.massFlux_diff hg hd
  have hb : 0 < B := by unfold B landauEntropyVariableBound; have := logProfileBound_pos l hL; positivity
  have hG := h.gradient_nonneg
  have hz : Differentiable ℝ (fun v => X v • Y v) := hx.smul hy
  refine integral_velocityDivergence hz ?_ ?_
  · refine (integrable_entropyEnvelope hg.pos B D).mono' hz.continuous.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_smul]
    exact mul_le_mul (hf.entropyVariable_bound hl hL hd v) (h.massFlux_bound hg hd.continuous v)
      (norm_nonneg _) (mul_nonneg hb.le (sq_nonneg _))
  · refine ((integrable_entropyEnvelope hg.pos B (massFluxScale G H K a)).add
      (integrable_entropyEnvelope hg.pos (G + 1) D)).mono'
      (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards with v
    have hx' : ‖fderiv ℝ X v‖ ≤ (G + 1) * bracket v ^ 2 := by
      have he : ‖_root_.gradient X v‖ = ‖fderiv ℝ X v‖ := (toDual ℝ Velocity).symm.norm_map _
      rw [← he, show _root_.gradient X v = _ from gradient_landauEntropyVariable hd hf.pos v]
      exact h.relative_score_bound v
    rw [norm_norm, fderiv_fun_smul (hx v) (hy v)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add
      (mul_le_mul (hf.entropyVariable_bound hl hL hd v) (h.massFlux_derivative_bound hg hd hf.pos v)
        (norm_nonneg _) (mul_nonneg hb.le (sq_nonneg _)))
      (mul_le_mul hx' (h.massFlux_bound hg hd.continuous v) (norm_nonneg _) (by positivity))

/-- The spatial expression for the time derivative of the entropy integrand. -/
def landauEntropyRate (f : Velocity → ℝ) (v : Velocity) :=
  landauEntropyVariable f v * velocityDivergence (landauMassFlux f) v

theorem FluxBounds.entropyRate_bound (h : FluxBounds f G H) (hg : FluxWeight f K a)
    (hf : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L) (hd : Differentiable ℝ f)
    (v : Velocity) :
    ‖landauEntropyRate f v‖ ≤ entropyEnvelope (landauEntropyVariableBound l L)
      (3 * massFluxScale G H K a) a v := by
  rw [landauEntropyRate, norm_mul, entropyEnvelope]
  have hx := hf.entropyVariable_bound hl hL hd v
  refine mul_le_mul hx ?_ (norm_nonneg _) ((norm_nonneg _).trans hx)
  rw [Real.norm_eq_abs, mul_assoc]
  exact (velocityDivergence_le (h.massFlux_diff hg hd v)).trans
    (mul_le_mul_of_nonneg_left (h.massFlux_derivative_bound hg hd hf.pos v) (by norm_num))

/-- The fixed-time identity, including integrability of both sides. -/
theorem FluxBounds.landau_entropy_ibp (h : FluxBounds f G H)
    (hf : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L) (hd : Differentiable ℝ f) :
    Integrable (landauDissipationDensity f) ∧ Integrable (landauEntropyRate f) ∧
    (∫ v, landauEntropyRate f v) = -landauEntropyDissipation f := by
  have hg := hf.fluxWeight hl hL
  have hx := landauEntropyVariable_diff hd hf.pos
  have hy := h.massFlux_diff hg hd
  obtain ⟨hi,hz⟩ := h.entropyFlux_integral hg hf hl hL hd
  obtain ⟨id,ip,he⟩ := h.landau_production hd hf.pos (hf.exponentialEnergy hl hL)
  have hr : (fun v => velocityDivergence
      (fun w => landauEntropyVariable f w • landauMassFlux f w) v -
      ⟪logGradient f v + v, landauMassFlux f v⟫_ℝ) = landauEntropyRate f := by
    funext v
    rw [velocityDivergence_smul (hx v) (hy v), gradient_landauEntropyVariable hd hf.pos,
      add_sub_cancel_right, landauEntropyRate]
  rw [← hr, integral_sub hi ip, hz, zero_sub, he]
  exact ⟨id, hi.sub ip, rfl⟩

end FengWangKac
