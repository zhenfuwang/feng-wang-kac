import FengWangKac.KacProcessSemigroup
import FengWangKac.KacProcessMarkov
import FengWangKac.KacPathDiffusion

/-! # Uniform integrability estimates for configuration observables -/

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
variable (h : Realization (propagator W hn) μ Q X)
include h

theorem dominated (ht : 0 ≤ t) : Q.map (X t) ≤ W.law := by
  rw [h.marginal ht]
  exact transport_bound h.initial ht

theorem comp_int (ht : 0 ≤ t) (hf : Integrable f W.law) :
    Integrable (fun x => f (X t x)) Q := by
  have hi := hf.mono_measure (h.dominated ht)
  exact (integrable_map_measure hi.aestronglyMeasurable (h.measurable _ ht).aemeasurable).mp hi

theorem integral_norm_le (ht : 0 ≤ t) (hf : Integrable f W.law) :
    (∫ x, ‖f (X t x)‖ ∂Q) ≤ ∫ V, ‖f V‖ ∂W.law := by
  have hi := hf.mono_measure (h.dominated ht)
  rw [← integral_map (h.measurable _ ht).aemeasurable hi.norm.aestronglyMeasurable]
  exact integral_mono_measure (h.dominated ht) (ae_of_all _ fun _ => norm_nonneg _) hf.norm

theorem ac (ht : 0 ≤ t) : Q.map (X t) ≪ volume :=
  (Measure.absolutelyContinuous_of_le (h.dominated ht)).trans W.law_ac

theorem agree (ht : 0 ≤ t) (he : f =ᵐ[volume] g) :
    (fun x => f (X t x)) =ᵐ[Q] fun x => g (X t x) :=
  (show Measure.QuasiMeasurePreserving (X t) Q volume from ⟨h.measurable _ ht,h.ac ht⟩).ae he

end Realization

end FengWangKac.KacProcess
