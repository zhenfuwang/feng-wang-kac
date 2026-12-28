import FengWangKac.KacProcessAnswerMeasure

/-! # A common law for the uncountable family of observations -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

variable {Q : Measure (Answers E)}

theorem yes_empty : yes (∅ : Finset (Observation E)) = univ := by ext; simp [yes]

theorem yes_insert : yes (insert i I) = yes I ∩ {ω | ω i = true} := by
  ext
  simp [yes,and_comm]

theorem yes_square (I : Finset (Observation E)) : yes I ∈ squares (Observation E) := by
  induction I using Finset.induction with
  | empty =>
    rw [yes_empty]
    exact ⟨isClopen_univ,MeasurableSet.univ⟩
  | insert i I _ ih =>
    rw [yes_insert]
    have ha : {ω : Answers E | ω i = true} ∈ squares (Observation E) :=
      ⟨(isClopen_discrete {true}).preimage (continuous_apply i),
        (show Measurable (fun ω : Answers E => ω i) from measurable_pi_apply i)
          (measurableSet_singleton true)⟩
    exact squares_ring.inter_mem ih ha

theorem measurable_yes (I : Finset (Observation E)) : MeasurableSet (yes I) :=
  (yes_square I).2

def AnswersLaw (P : Propagator ρ) (μ : Measure E) (Q : Measure (Answers E)) : Prop :=
  ∀ ⦃I t ν⦄, Record P μ I t ν → Q (yes I) = ν univ

theorem AnswersLaw.total (h : AnswersLaw P μ Q) : Q univ = μ univ := by
  simpa only [yes_empty] using h Record.start

theorem answers_law (P : Propagator ρ) (hm : μ ≤ ρ) :
    ∃ Q, AnswersLaw P μ Q := by
  obtain ⟨p,he,ha,h⟩ := answer_content P hm
  obtain ⟨Q,hQ⟩ := measure_of_answers p he ha
  exact ⟨Q,fun I _ _ hr => (hQ _ (yes_square I)).trans (h hr)⟩

end FengWangKac.KacProcess
