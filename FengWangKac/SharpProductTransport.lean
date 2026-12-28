import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independent products of the one-coordinate sampling map -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

abbrev Block (E : Type*) (n : ℕ) := Fin n → E

abbrev iid (μ : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

def sample (g : E → G) (n : ℕ) (x : Block E n) : Block G n := g ∘ x

theorem sample_measurable (hg : Measurable g) (n : ℕ) : Measurable (sample g n) :=
  measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i)

theorem product_transport [IsProbabilityMeasure μ] (hg : MeasurePreserving g μ ν)
    (n : ℕ) : MeasurePreserving (sample g n) (iid μ n) (iid ν n) := by
  letI := Measure.isProbabilityMeasure_map (μ := μ) hg.measurable.aemeasurable
  refine ⟨sample_measurable hg.measurable n,?_⟩
  have he := Measure.pi_map_pi (μ := fun _ : Fin n => μ) (f := fun _ => g)
    (fun _ => hg.measurable.aemeasurable)
  rw [← hg.map_eq]
  exact he

end FengWangKac.Sharp.Borel
