import FengWangKac.SharpSkewSplit

/-! # The contraction has zero integral at the reference density -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Skew
open DualFlux

variable {N : ℕ} {f g ψ : Velocity → ℝ} {φ : Velocity → Velocity}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {G H l L : ℝ} {μ : Measure Velocity}

theorem lift_one (hf : PositiveDensity f) {b : Velocity → ℝ}
    (hi : Integrable b (hf.law : Measure Velocity)) :
    Integrable (fun V : Configuration 1 => b (V 0) * tensorDensity f V) := by
  have ht : Integrable (fun V : Configuration 1 => b (V 0))
      (ParticleFisher.law (tensorDensity f)) := hf.one_law.integrable_comp_of_integrable hi
  have hu := ParticleFisher.integrable_law (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le) ht
  simpa only [smul_eq_mul,mul_comm] using hu

theorem score_second (h : FluxBounds f G H) (hi : Integrable (fun v => bracket v ^ 2) μ) :
    Integrable (fun v => ‖logGradient f v‖^2) μ := by
  refine (hi.const_mul (G^2)).mono' (h.diff.continuous.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.gradient _) _

theorem reference_integrable (h : FluxBounds f G H) (hc : Continuous φ)
    [IsProbabilityMeasure μ] (hi : Integrable (fun v => bracket v ^ 2) μ)
    (ht : Integrable (fun v => ‖φ v‖^4) μ) (w : Velocity) :
    Integrable (fun v => contraction φ v w (logGradient f v)) μ ∧
    Integrable (fun v => radial φ v w) μ := by
  have hx : Integrable (fun v => ‖φ v‖^4 * 1) μ := by simpa using ht
  have hu : Integrable (fun v => ‖logGradient f v‖^2 * 1) μ := by
    simpa using score_second h hi
  have hw := integrable_const (μ := μ) (bracket w ^ 4 * 1)
  have hp := integrable_const (μ := μ) (1:ℝ)
  have hy := contraction_integrable hc measurable_id (measurable_const (a := w))
    h.diff.continuous.aemeasurable hp hx hw hu
  have hr := radial_integrable hc measurable_id (measurable_const (a := w)) hp hx hw
  simpa only [id_eq,mul_one] using And.intro hy hr

theorem reference_zero (hf : PositiveDensity f) (hs : ContDiff ℝ 1 f)
    (h : FluxBounds f G H) (hψ : ContDiff ℝ ∞ ψ) (he : gradient ψ = φ)
    (hi : Integrable (fun v => bracket v ^ 2) (hf.law : Measure Velocity))
    (ht : Integrable (fun v => ‖φ v‖^4) (hf.law : Measure Velocity)) (w : Velocity) :
    Integrable (fun v => contraction φ v w (logGradient f v)) (hf.law : Measure Velocity) ∧
    (∫ v, contraction φ v w (logGradient f v) ∂(hf.law : Measure Velocity)) = 0 := by
  subst φ
  obtain ⟨hu,hr⟩ := reference_integrable h (Bernstein.smooth_gradient hψ).continuous hi ht w
  refine ⟨hu,?_⟩
  let b (V : Configuration 1) := contraction (gradient ψ) (V 0) w (logGradient f (V 0))
  refine (hf.integral_one b).trans ?_
  exact contraction_zero (tensor_compact hs hf.pos (0 : Fin 1)) hψ (fun _ => w)
    contDiff_const (fun _ _ => rfl) (lift_one hf hu) (lift_one hf hr)

end FengWangKac.Sharp.Skew
