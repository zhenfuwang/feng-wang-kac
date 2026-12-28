import FengWangKac.KacLinearNoise

/-! # The compensated process and local energy of each linear functional -/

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
  (hc : PairCost W) (L : Configuration N →L[ℝ] ℝ)

include h hc

theorem linear_rate : Ito.Rate Q h.filtration (action L X) :=
  h.rate (generator_measurable L.contDiff) (hc.generator L hn)

theorem linear_energy : Ito.FiniteEnergy Q (testPair X L).1 :=
  ⟨(noiseGradient_measurable L.contDiff).comp h.joint,
    h.local_integrable ((noiseGradient_measurable L.contDiff).norm.pow_const 2) (hc.noise L hn)⟩

theorem linear_process : Ito.Process h.filtration (martingalePart L X) := by
  have hd := h.linear_rate hc L
  refine ⟨?_,?_,Ito.compensated_zero _ _⟩
  · exact ((L.continuous.measurable.comp h.joint).sub
      ((L.continuous.measurable.comp (h.measurable 0)).comp measurable_snd)).sub
        (Ito.drift_joint hd.joint)
  intro t ht
  exact ((L.continuous.measurable.comp (h.adapted ht)).sub
    (L.continuous.measurable.comp ((h.adapted le_rfl).mono (h.filtration.mono ht) le_rfl))).sub
      (hd.adapted ht)

theorem linear_continuous :
    ∀ᵐ x ∂Q, ContinuousOn (fun t => martingalePart L X t x) (Ici 0) :=
  (h.linear_rate hc L).compensated_continuous (X := observation L X)
    (ae_of_all _ fun x => (L.continuous.comp (h.continuous x)).continuousOn)

end Sample

end FengWangKac.KacProcess
