import FengWangKac.KacProcessHistory

/-! # Agreement of recorded answers with observations of the decoded states -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

variable {Q : Measure (Answers E)} [IsFiniteMeasure Q]
variable {e : E → ℕ → Bool} [Nonempty E]

theorem AnswersLaw.event (h : AnswersLaw P μ Q) (he : MeasurableEmbedding e) (i : Observation E) :
    read he i.time ⁻¹' i.event =ᵐ[Q] yes {i} := by
  have hr := Record.empty P μ i.nonneg
  have hQ := h.read_map he hr
  rw [yes_empty,Measure.restrict_univ] at hQ
  have hx : Record P μ {i} i.time ((P.act i.time μ).restrict i.event) := Record.hit i hr
  have hb : Q (read he i.time ⁻¹' i.event) = P.act i.time μ i.event := by
    rw [← Measure.map_apply (measurable_read he _) i.measurable,hQ]
  have hy := h hx
  rw [Measure.restrict_apply_univ] at hy
  have hi : Q ((read he i.time ⁻¹' i.event) ∩ yes {i}) = P.act i.time μ i.event := by
    rw [← Measure.restrict_apply (measurable_read he _ i.measurable),
      ← Measure.map_apply (measurable_read he _) i.measurable,h.read_map he hx,
      Measure.restrict_apply_self]
  have hm : NullMeasurableSet ((read he i.time ⁻¹' i.event) ∩ yes {i}) Q :=
    ((measurable_read he i.time i.measurable).inter (measurable_yes {i})).nullMeasurableSet
  exact (ae_eq_of_subset_of_measure_ge inter_subset_left (hb.trans hi.symm).le
    hm (measure_ne_top _ _)).symm.trans
    (ae_eq_of_subset_of_measure_ge inter_subset_right (hy.trans hi.symm).le hm
      (measure_ne_top _ _))

theorem AnswersLaw.history_eq (h : AnswersLaw P μ Q) (he : MeasurableEmbedding e)
    (I : Finset (Observation E)) : history (read he) I =ᵐ[Q] yes I := by
  have heq : ∀ᵐ ω ∂Q, ∀ i ∈ I, read he i.time ω ∈ i.event ↔ ω i = true := by
    refine (ae_ball_iff (Finset.countable_toSet I)).mpr fun i _ => ?_
    filter_upwards [h.event he i] with ω hx
    change (ω ∈ read he i.time ⁻¹' i.event) = (ω ∈ yes {i}) at hx
    simpa [yes] using iff_of_eq hx
  filter_upwards [heq] with ω hω
  exact propext (forall_congr' fun i => forall_congr' fun hi => hω i hi)

end FengWangKac.KacProcess
