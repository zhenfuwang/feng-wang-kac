import FengWangKac.KacGeneratorLinear

/-! # Linearity of compensated tests at every deterministic time -/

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

namespace Sample

variable [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
include h

theorem part_linear (hf : f ∈ KacTest.space N) (hg : g ∈ KacTest.space N)
    (c : ℝ) (ht : 0 ≤ t) :
    martingalePart (f + c • g) X t =ᵐ[Q]
      fun x => martingalePart f X t x + c * martingalePart g X t x := by
  filter_upwards [(h.drift_rate hf.1 hf.2).path_integrable ht,
    (h.drift_rate hg.1 hg.2).path_integrable ht] with x hi hj
  have he : Ito.driftIntegral (action (f + c • g) X) t x =
      Ito.driftIntegral (action f X) t x + c * Ito.driftIntegral (action g X) t x := by
    simp only [Ito.driftIntegral,Ito.accum,action,generator_linear hf.1 hg.1]
    rw [integral_add hi (hj.const_mul c),integral_const_mul]
  simp only [martingalePart,Ito.compensated,he,observation,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem part_process (hf : f ∈ KacTest.space N) :
    Ito.Process h.filtration (martingalePart f X) := by
  have hd := h.drift_rate hf.1 hf.2
  refine ⟨?_,?_,Ito.compensated_zero _ _⟩
  · exact ((hf.1.continuous.measurable.comp h.joint).sub
      ((hf.1.continuous.measurable.comp (h.measurable 0)).comp measurable_snd)).sub
        (Ito.drift_joint hd.joint)
  intro t ht
  exact ((hf.1.continuous.measurable.comp (h.adapted ht)).sub
    (hf.1.continuous.measurable.comp ((h.adapted le_rfl).mono (h.filtration.mono ht) le_rfl))).sub
      (hd.adapted ht)

end Sample

end FengWangKac.KacProcess
