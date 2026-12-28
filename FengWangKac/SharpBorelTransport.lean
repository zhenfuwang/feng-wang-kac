import FengWangKac.SharpRealTransport
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # A measurable probability-preserving map onto any standard Borel target -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Sampling

variable {μ ν : Measure ℝ} {x y t u : ℝ}

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]

theorem diffuse_map {f : E → G} (hf : MeasurableEmbedding f) (ρ : Measure E)
    [MeasurableSingletonClass G] [NoAtoms ρ] : NoAtoms (ρ.map f) := by
  constructor
  intro x
  rw [Measure.map_apply hf.measurable (measurableSet_singleton _)]
  exact Set.Subsingleton.measure_zero
    (fun a ha b hb => hf.injective ((show f a = x from ha).trans (show f b = x from hb).symm)) ρ

theorem borel_transport (ρ : Measure E) (π : Measure G)
    [StandardBorelSpace E] [StandardBorelSpace G]
    [IsProbabilityMeasure ρ] [NoAtoms ρ] [IsProbabilityMeasure π] :
    ∃ f, MeasurePreserving f ρ π := by
  obtain ⟨y,_⟩ := (ae_of_all π fun _ => True.intro).exists
  letI : Nonempty G := ⟨y⟩
  have he := measurableEmbedding_embeddingReal E
  have hg := measurableEmbedding_embeddingReal G
  letI := diffuse_map he ρ
  letI := Measure.isProbabilityMeasure_map (μ := ρ) he.measurable.aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ := π) hg.measurable.aemeasurable
  have h₁ : MeasurePreserving (embeddingReal E) ρ (ρ.map (embeddingReal E)) :=
    ⟨he.measurable,rfl⟩
  have h₂ : MeasurePreserving hg.invFun (π.map (embeddingReal G)) π := by
    refine ⟨hg.measurable_invFun,?_⟩
    rw [Measure.map_map hg.measurable_invFun hg.measurable,
      hg.leftInverse_invFun.id,Measure.map_id]
  exact ⟨_,h₂.comp ((real_transport _ _).comp h₁)⟩

end FengWangKac.Sharp.Sampling
