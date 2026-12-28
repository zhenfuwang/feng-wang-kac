import FengWangKac.KacProcessBits

/-! # Recording a countable family of separating observations at one time -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

variable {e : E → ℕ → Bool} (he : Measurable e)

def question (t : ℝ) (ha : MeasurableSet A) : Observation E :=
  ⟨max 0 t,le_max_left _ _,A,ha⟩

theorem Record.question (h : Record P μ I t ν) (ha : MeasurableSet A) :
    Record P μ (insert (KacProcess.question t ha) I) t (ν.restrict A) := by
  have hx : (KacProcess.question t ha).time = t := max_eq_right h.nonneg
  have h' : Record P μ I (KacProcess.question t ha).time ν := by rwa [hx]
  have hy := Record.hit (KacProcess.question t ha) h'
  rw [hx] at hy
  exact hy

def digit {e : E → ℕ → Bool} (he : Measurable e) (t : ℝ) (n : ℕ) : Observation E :=
  question t (((measurable_pi_apply n).comp he) (measurableSet_singleton true))

def code {e : E → ℕ → Bool} (he : Measurable e) (t : ℝ) (ω : Answers E) (n : ℕ) : Bool := ω (digit he t n)

theorem measurable_code (t : ℝ) : Measurable (code he t) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (digit he t n)

theorem Record.code (h : Record P μ I t ν) (L : Finset ℕ) :
    ∃ J, Record P μ J t (ν.restrict (e ⁻¹' bits L)) ∧
      yes J = yes I ∩ (KacProcess.code he t ⁻¹' bits L) := by
  induction L using Finset.induction with
  | empty =>
    refine ⟨I,?_,?_⟩
    · simpa [bits] using h
    · simp [bits]
  | insert n L _ ih =>
    obtain ⟨J,hJ,hY⟩ := ih
    refine ⟨insert (digit he t n) J,?_,?_⟩
    · rw [bits_insert,preimage_inter,← Measure.restrict_restrict]
      · exact hJ.question _
      · exact ((measurable_pi_apply n).comp he) (measurableSet_singleton true)
    · rw [yes_insert,hY,bits_insert,preimage_inter,inter_assoc,
        inter_comm (KacProcess.code he t ⁻¹' bits L)]
      rfl

end FengWangKac.KacProcess
