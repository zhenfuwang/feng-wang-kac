import FengWangKac.BoltzmannMatchingNumber

/-! # Deleting labels, creating an edge, and the sensitivity of a maximum matching -/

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

omit [MeasurableSpace α]

theorem Valid.without (h : Valid I M) (hi : ∀ e ∈ M, i ∉ ends e) :
    Valid (I.erase i) M :=
  ⟨h.ordered,fun e he _ hj => mem_erase.mpr ⟨fun hji => hi e he (hji ▸ hj),
    h.inside e he hj⟩,h.separate⟩

theorem deletion (I : Finset (Fin n)) (E : Set (α × α)) (X : Fin n → α) (i : Fin n) :
    number I E X ≤ number (I.erase i) E X + 1 := by
  obtain ⟨M,h,hr,hM⟩ := maximum I E X
  rw [hM]
  by_cases hi : ∃ e ∈ M, i ∈ ends e
  · obtain ⟨e,he,hi⟩ := hi
    have hu : Valid (I.erase i) (M.erase e) := by
      refine (h.sub (erase_subset _ _)).without ?_
      intro d hd hd'
      obtain ⟨hne,hd⟩ := mem_erase.mp hd
      exact hne (h.unique hd he hd' hi)
    have he' := hu.le_number (E := E) (X := X) (fun d hd => hr _ (mem_of_mem_erase hd))
    rw [← card_erase_add_one he]
    exact Nat.add_le_add_right he' _
  push Not at hi
  exact (h.without hi).le_number hr |>.trans (Nat.le_succ _)

theorem change_one (he : ∀ j, j ≠ i → X j = Y j) (I : Finset (Fin n)) (E : Set (α × α)) :
    number I E X ≤ number I E Y + 1 := by
  have hu : number (I.erase i) E X = number (I.erase i) E Y :=
    number_eq (fun _ hj => he _ (mem_erase.mp hj).1) _
  exact (deletion I E X i).trans (Nat.add_le_add_right (hu.trans_le
    (number_mono (erase_subset _ _) fun _ _ _ _ _ => id)) _)

theorem change_two (he : ∀ k, k ≠ i → k ≠ j → X k = Y k)
    (I : Finset (Fin n)) (E : Set (α × α)) :
    number I E X ≤ number I E Y + 2 := by
  have hu : number ((I.erase i).erase j) E X = number ((I.erase i).erase j) E Y :=
    number_eq (fun _ hk => he _ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1) _
  have hs : (I.erase i).erase j ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have hv := hu.trans_le (number_mono hs (Y := Y) (E' := E) fun _ _ _ _ _ => id)
  have h₁ := deletion I E X i
  have h₂ := deletion (I.erase i) E X j
  omega

def Isolated (E : Set (α × α)) (X : Fin n → α) (i : Fin n) :=
  ∀ j, (X i,X j) ∉ E ∧ (X j,X i) ∉ E

theorem Realized.avoids (h : Realized M E X) (hi : Isolated E X i) (he : e ∈ M) :
    i ∉ ends e := by
  simp only [ends,Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl)
  · exact (hi _).1 (h e he)
  exact (hi _).2 (h e he)

theorem isolated_restriction (hi : Isolated E X i) (hj : Isolated E X j) :
    number Finset.univ E X = number (Finset.univ \ ends (i,j)) E X := by
  apply le_antisymm _ (number_mono sdiff_subset fun _ _ _ _ _ => id)
  obtain ⟨M,h,hr,hM⟩ := maximum Finset.univ E X
  rw [hM]
  have hu : Valid (Finset.univ \ ends (i,j)) M := by
    refine ⟨h.ordered,?_,h.separate⟩
    intro e he k hk
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [ends,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact hr.avoids hi he hk
    exact hr.avoids hj he hk
  exact hu.le_number hr

theorem unaffected_number (he : ∀ k, k ≠ i → k ≠ j → X k = Y k) (E : Set (α × α)) :
    number (Finset.univ \ ends (i,j)) E X = number (Finset.univ \ ends (i,j)) E Y := by
  apply number_eq
  intro k hk
  have hu := (mem_sdiff.mp hk).2
  simp only [ends,Finset.mem_insert,Finset.mem_singleton,not_or] at hu
  exact he _ hu.1 hu.2

theorem isolated_mono (hi : Isolated E X i) (hj : Isolated E X j)
    (he : ∀ k, k ≠ i → k ≠ j → X k = Y k) :
    number Finset.univ E X ≤ number Finset.univ E Y := by
  rw [isolated_restriction hi hj,unaffected_number he]
  exact number_mono sdiff_subset fun _ _ _ _ _ => id

theorem create (hi : Isolated E X i) (hj : Isolated E X j)
    (he : ∀ k, k ≠ i → k ≠ j → X k = Y k) (hij : i < j) (hE : (Y i,Y j) ∈ E) :
    number Finset.univ E X + 1 ≤ number Finset.univ E Y := by
  rw [isolated_restriction hi hj,unaffected_number he]
  obtain ⟨M,h,hr,hM⟩ := maximum (Finset.univ \ ends (i,j)) E Y
  rw [hM,← card_insert_of_notMem h.unused]
  apply (h.add hij (subset_univ _)).le_number
  intro e hm
  rcases mem_insert.mp hm with rfl|hm
  · exact hE
  exact hr _ hm

end Matching

end FengWangKac.Boltzmann
