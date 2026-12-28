import FengWangKac.KacNoiseLinear

/-! # Local square integrability of the noise gradients -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

theorem noiseGradient_integrable (W : RadialWeight N)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (fun V => ‖noiseGradient φ V‖ ^ 2) W.law := by
  have h₂ := diffusion_integrable W (hc.pow 2) (compact_power hk (by decide : 0 < 2))
  have h₁ := diffusion_integrable W hc hk
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuous hc.continuous
  have hi := (h₁.bdd_mul hc.continuous.measurable.aestronglyMeasurable ⟨K,hK⟩).const_mul 2
  refine (h₂.sub hi).congr (ae_of_all _ fun V => ?_)
  simp only [Pi.sub_apply,noiseGradient_sq,generator_square hc]
  ring

theorem Sample.noise_integrable [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Ito.Local Q (fun w => ‖noiseGradient φ (X w.1 w.2)‖ ^ 2) :=
  h.local_integrable ((noiseGradient_measurable hc).norm.pow_const 2)
    (noiseGradient_integrable W hc hk)

theorem Sample.phase_noise [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Ito.Balance Q h.filtration (Ito.wave (martingalePart φ X))
      (Ito.damping (martingalePart φ X) (fun w => ‖noiseGradient φ (X w.1 w.2)‖ ^ 2)) := by
  simp_rw [noiseGradient_sq]
  exact h.compensated_phase hc hk

end FengWangKac.KacProcess
