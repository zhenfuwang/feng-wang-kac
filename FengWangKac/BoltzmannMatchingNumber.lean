import FengWangKac.BoltzmannMatchingProduct

/-! # The maximum number of disjoint observed edges -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {P Q : α × α → ℝ} {E E' : Set (α × α)} {X Y : Fin n → α}

open Finset

def Realized (M : Finset (Fin n × Fin n)) (E : Set (α × α)) (X : Fin n → α) :=
  ∀ e ∈ M, (X e.1,X e.2) ∈ E

def observed (I : Finset (Fin n)) (E : Set (α × α)) (X : Fin n → α) : Finset (Finset (Fin n × Fin n)) := by
  classical
  exact (family I).filter fun M => Realized M E X

def number (I : Finset (Fin n)) (E : Set (α × α)) (X : Fin n → α) : ℕ :=
  (observed I E X).sup card

omit [MeasurableSpace α] in
theorem observed_iff : M ∈ observed I E X ↔ Valid I M ∧ Realized M E X := by
  classical
  simp [observed]

omit [MeasurableSpace α] in
theorem maximum (I : Finset (Fin n)) (E : Set (α × α)) (X : Fin n → α) :
    ∃ M, Valid I M ∧ Realized M E X ∧ number I E X = M.card := by
  have h : (observed I E X).Nonempty :=
    ⟨∅,observed_iff.mpr ⟨valid_empty _,by simp [Realized]⟩⟩
  obtain ⟨M,hM,hu⟩ := Finset.exists_mem_eq_sup _ h card
  exact ⟨M,(observed_iff.mp hM).1,(observed_iff.mp hM).2,hu⟩

omit [MeasurableSpace α] in
theorem Valid.le_number (h : Valid I M) (hr : Realized M E X) :
    M.card ≤ number I E X :=
  Finset.le_sup (f := card) (observed_iff.mpr ⟨h,hr⟩)

omit [MeasurableSpace α] in
theorem twice_number (I : Finset (Fin n)) (E : Set (α × α)) (X : Fin n → α) :
    2 * number I E X ≤ I.card := by
  obtain ⟨_,h,_,he⟩ := maximum I E X
  exact he.symm ▸ h.size

omit [MeasurableSpace α] in
theorem number_mono (hs : I ⊆ J) (he : ∀ i ∈ I, ∀ j ∈ I, i < j →
    (X i,X j) ∈ E → (Y i,Y j) ∈ E') :
    number I E X ≤ number J E' Y := by
  obtain ⟨M,h,hr,hu⟩ := maximum I E X
  rw [hu]
  apply (h.mono hs).le_number
  intro e hm
  exact he _ (h.inside e hm (by simp [ends])) _ (h.inside e hm (by simp [ends]))
    (h.ordered e hm) (hr e hm)

omit [MeasurableSpace α] in
theorem number_eq (he : ∀ i ∈ I, X i = Y i) (E : Set (α × α)) :
    number I E X = number I E Y := by
  apply le_antisymm <;> apply number_mono (Subset.refl I) <;>
    intro i hi j hj _ <;> rw [he i hi,he j hj] <;> exact id

theorem measurable_number (I : Finset (Fin n)) (he : MeasurableSet E) :
    Measurable (number I E) := by
  apply measurable_of_Ici
  intro k
  have h (M : Finset (Fin n × Fin n)) :
      MeasurableSet {X : Fin n → α | Realized M E X} := by
    simp only [Realized,setOf_forall]
    apply MeasurableSet.iInter
    intro e
    apply MeasurableSet.iInter
    intro _
    exact he.preimage (show Measurable (fun X : Fin n → α => (X e.1,X e.2)) by fun_prop)
  have hu : number I E ⁻¹' Ici k = ⋃ M ∈ (family I).filter (fun M => k ≤ M.card),
      {X : Fin n → α | Realized M E X} := by
    ext X
    simp only [Set.mem_preimage,Set.mem_Ici,Set.mem_iUnion,mem_filter,mem_family,mem_setOf_eq]
    constructor
    · intro hk
      obtain ⟨M,hM,hr,hm⟩ := maximum I E X
      exact ⟨M,⟨hM,hk.trans_eq hm⟩,hr⟩
    rintro ⟨M,⟨hM,hm⟩,hr⟩
    exact hm.trans (hM.le_number hr)
  rw [hu]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun M _ => h M)

end Matching

end FengWangKac.Boltzmann
