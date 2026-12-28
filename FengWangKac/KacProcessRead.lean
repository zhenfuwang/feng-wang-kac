import FengWangKac.KacProcessCode

/-! # Decoding actual particle states on the common probability space -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

variable {Q : Measure (Answers E)} [IsFiniteMeasure Q]
variable {e : E → ℕ → Bool}

theorem AnswersLaw.code_map (h : AnswersLaw P μ Q) (he : Measurable e)
    (hr : Record P μ I t ν) :
    (Q.restrict (yes I)).map (code he t) = ν.map e := by
  apply bits_ext
  intro L
  obtain ⟨J,hJ,hY⟩ := hr.code he L
  rw [Measure.map_apply (measurable_code _ _) (measurable_bits L),
    Measure.restrict_apply ((measurable_code _ _) (measurable_bits L)),inter_comm,← hY,
    h hJ,Measure.restrict_apply_univ,Measure.map_apply he (measurable_bits L)]

variable [Nonempty E]

def read (he : MeasurableEmbedding e) (t : ℝ) :=
  he.invFun ∘ code he.measurable t

theorem measurable_read (he : MeasurableEmbedding e) (t : ℝ) : Measurable (read he t) :=
  he.measurable_invFun.comp (measurable_code _ _)

theorem AnswersLaw.read_map (h : AnswersLaw P μ Q) (he : MeasurableEmbedding e)
    (hr : Record P μ I t ν) : (Q.restrict (yes I)).map (read he t) = ν := by
  rw [read,← Measure.map_map he.measurable_invFun (measurable_code _ _),
    h.code_map _ hr,Measure.map_map he.measurable_invFun he.measurable,
    he.leftInverse_invFun.comp_eq_id,Measure.map_id]

theorem code_exists (E : Type*) [MeasurableSpace E] [StandardBorelSpace E] :
    ∃ e : E → ℕ → Bool, MeasurableEmbedding e := by
  obtain ⟨e,hm,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated E
  exact ⟨e,hm.measurableEmbedding hi⟩

end FengWangKac.KacProcess
