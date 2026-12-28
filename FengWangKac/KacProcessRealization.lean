import FengWangKac.KacProcessSample

/-! # Realization of the propagator by a single configuration process -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X : ℝ → Ω → E}

theorem realize [Nonempty E] [StandardBorelSpace E] [IsFiniteMeasure ρ]
    (P : Propagator ρ) (hm : μ ≤ ρ) :
    ∃ (Q : Measure (Answers E)) (X : ℝ → Answers E → E),
      Q univ = μ univ ∧ Realization P μ Q X := by
  obtain ⟨Q,h⟩ := answers_law P hm
  obtain ⟨e,he⟩ := code_exists E
  letI := isFiniteMeasure_of_le _ hm
  letI : IsFiniteMeasure Q := ⟨by rw [h.total]; exact measure_lt_top _ _⟩
  refine ⟨Q,read he,h.total,hm,fun t _ => measurable_read he t,?_⟩
  intro I t ν hν
  rw [Measure.restrict_congr_set (h.history_eq he I),h.read_map he hν]

namespace Realization

theorem marginal (h : Realization P μ Q X) (ht : 0 ≤ t) :
    Q.map (X t) = P.act t μ := by
  simpa only [history_empty,Measure.restrict_univ] using h.residual (Record.empty P μ ht)

theorem start (h : Realization P μ Q X) : Q.map (X 0) = μ :=
  (h.marginal le_rfl).trans (P.start h.initial)

theorem finite (h : Realization P μ Q X) (hs : 0 ≤ s) (hst : s ≤ t)
    (hi : ∀ i ∈ I, i.time ≤ s) :
    (Q.restrict (history X I)).map (X t) =
      P.act (t-s) ((Q.restrict (history X I)).map (X s)) := by
  obtain ⟨ν,hν⟩ := record_exists P μ hs hi
  rw [h.residual hν,h.residual (hν.move hst)]

end Realization

end FengWangKac.KacProcess
