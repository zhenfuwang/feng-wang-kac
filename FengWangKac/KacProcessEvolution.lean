import FengWangKac.KacProcessIntegral

/-! # The forward equation after an arbitrary past event -/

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

namespace Realization

theorem future (h : Realization (propagator W hn) μ Q X)
    (hs : 0 ≤ s) (ha : MeasurableSet[past X s] U) :
    ∃ F, Curve W F ∧ ∀ r, s ≤ r → ∀ f : Configuration N → ℝ, Integrable f W.law →
      (∫ x in U, f (X r x) ∂Q) = ∫ V, f V * F (r-s) V := by
  let η := (Q.restrict U).map (X s)
  have hη : η ≤ W.law := h.restricted_le hs U
  have hF := (flow_spec hη).1
  refine ⟨flow W η,hF,?_⟩
  intro r hr f hf
  have hm : (Q.restrict U).map (X r) = law (flow W η (r-s)) := h.markov hs hr ha
  have hi := hf.mono_measure (h.restricted_le (hs.trans hr) U)
  rw [← integral_map (h.measurable _ (hs.trans hr)).aemeasurable hi.aestronglyMeasurable,hm]
  have hp := hF.packet (r-s) (sub_nonneg.mpr hr)
  exact integral_law hp.int hp.pos _

end Realization

end FengWangKac.KacProcess
