import FengWangKac.BoltzmannMatchingDeletion

/-! # Relabelling invariance of a symmetric matching observable -/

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

def Symmetric (E : Set (α × α)) := ∀ x y, (x,y) ∈ E → (y,x) ∈ E

def rename (ρ : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :=
  if ρ e.1 < ρ e.2 then (ρ e.1,ρ e.2) else (ρ e.2,ρ e.1)

theorem ends_rename (ρ : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    ends (rename ρ e) = (ends e).image ρ := by
  rw [rename]
  split <;> simp [ends,Finset.pair_comm]

theorem Valid.rename_disjoint (h : Valid I M) (ρ : Equiv.Perm (Fin n))
    (he : e ∈ M) (he' : e' ∈ M) (hne : e ≠ e') :
    Disjoint (ends (rename ρ e)) (ends (rename ρ e')) := by
  rw [ends_rename,ends_rename,disjoint_image ρ.injective]
  exact h.separate he he' hne

theorem Valid.rename_card (h : Valid I M) (ρ : Equiv.Perm (Fin n)) :
    (M.image (rename ρ)).card = M.card := by
  apply card_image_of_injOn
  intro e he e' he' ha
  by_contra hne
  have hd := h.rename_disjoint ρ he he' hne
  rw [ha] at hd
  have hp : (rename ρ e').1 ∈ ends (rename ρ e') := by simp [ends]
  exact disjoint_left.mp hd hp hp

theorem Valid.rename_valid (h : Valid I M) (ρ : Equiv.Perm (Fin n)) :
    Valid Finset.univ (M.image (rename ρ)) := by
  refine ⟨?_,fun _ _ => subset_univ _,?_⟩
  · intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    have hn := ρ.injective.ne (h.ordered _ he).ne
    unfold rename
    split
    · assumption
    next ha => exact lt_of_le_of_ne (not_lt.mp ha) hn.symm
  intro d hd d' hd' hne
  obtain ⟨e,he,rfl⟩ := mem_image.mp hd
  obtain ⟨e',he',rfl⟩ := mem_image.mp hd'
  exact h.rename_disjoint ρ he he' (fun h => hne (congrArg _ h))

theorem number_relabel_le (hE : Symmetric E) (X : Fin n → α) (ρ : Equiv.Perm (Fin n)) :
    number Finset.univ E (X ∘ ρ) ≤ number Finset.univ E X := by
  obtain ⟨M,h,hr,hM⟩ := maximum Finset.univ E (X ∘ ρ)
  rw [hM,← h.rename_card ρ]
  apply (h.rename_valid ρ).le_number
  intro d hd
  obtain ⟨e,he,rfl⟩ := mem_image.mp hd
  have hu := hr e he
  rw [rename]
  split
  · exact hu
  exact hE _ _ hu

theorem number_relabel (hE : Symmetric E) (X : Fin n → α) (ρ : Equiv.Perm (Fin n)) :
    number Finset.univ E (X ∘ ρ) = number Finset.univ E X := by
  refine le_antisymm (number_relabel_le hE X ρ) ?_
  simpa [Function.comp_def] using number_relabel_le hE (X ∘ ρ) ρ.symm

end Matching

end FengWangKac.Boltzmann
