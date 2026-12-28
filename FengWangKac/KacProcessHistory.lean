import FengWangKac.KacProcessRead

/-! # Finite histories for a configuration process -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

variable {Ω : Type*} {X : ℝ → Ω → E}

def history (X : ℝ → Ω → E) (I : Finset (Observation E)) : Set Ω :=
  {ω | ∀ i ∈ I, X i.time ω ∈ i.event}

theorem history_empty : history X ∅ = univ := by ext; simp [history]

theorem history_singleton : history X {i} = X i.time ⁻¹' i.event := by ext; simp [history]

theorem history_union : history X (I ∪ J) = history X I ∩ history X J := by
  ext
  simp [history,or_imp,forall_and]

theorem history_measurable [MeasurableSpace Ω] (hm : ∀ t, 0 ≤ t → Measurable (X t)) (I) :
    MeasurableSet (history X I) := by
  have he : history X I = ⋂ i ∈ I, X i.time ⁻¹' i.event := by ext; simp [history]
  rw [he]
  exact MeasurableSet.biInter (Finset.countable_toSet I) fun i _ =>
    hm _ i.nonneg i.measurable

theorem record_exists (P : Propagator ρ) (μ : Measure E) (ht : 0 ≤ t)
    (hi : ∀ i ∈ I, i.time ≤ t) : ∃ ν, Record P μ I t ν := by
  induction I using Finset.strongInductionOn generalizing t with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hs
    · exact ⟨_,Record.empty P μ ht⟩
    obtain ⟨i,his,hmax⟩ := I.exists_max_image Observation.time hs
    obtain ⟨ν,hν⟩ := ih _ (Finset.erase_ssubset his) i.nonneg
      (fun j hj => hmax j (Finset.mem_of_mem_erase hj))
    have h := (Record.hit i hν).move (hi i his)
    rw [Finset.insert_erase his] at h
    exact ⟨_,h⟩

/-- Equality in law with the evolution, also after any finite list
of observations made at or before the evaluation time. -/
structure Realization [MeasurableSpace Ω] (P : Propagator ρ) (μ : Measure E) (Q : Measure Ω)
    (X : ℝ → Ω → E) : Prop where
  initial : μ ≤ ρ
  measurable : ∀ t, 0 ≤ t → Measurable (X t)
  residual : ∀ ⦃I t ν⦄, Record P μ I t ν → (Q.restrict (history X I)).map (X t) = ν

end FengWangKac.KacProcess
