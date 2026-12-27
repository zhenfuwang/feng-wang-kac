import FengWangKac.BoltzmannPairs

/-! # Matchings on a finite subset of the particle labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}

open Finset

def ends (e : Fin n × Fin n) : Finset (Fin n) := {e.1,e.2}

def vertices (M : Finset (Fin n × Fin n)) := M.biUnion ends

structure Valid (I : Finset (Fin n)) (M : Finset (Fin n × Fin n)) : Prop where
  ordered : ∀ e ∈ M, e.1 < e.2
  inside : ∀ e ∈ M, ends e ⊆ I
  separate : M.toSet.PairwiseDisjoint ends

def family (I : Finset (Fin n)) : Finset (Finset (Fin n × Fin n)) := by
  classical
  exact univ.filter (Valid I)

@[simp] theorem mem_family : M ∈ family I ↔ Valid I M := by
  classical
  simp [family]

theorem valid_empty (I : Finset (Fin n)) : Valid I ∅ :=
  ⟨by simp,by simp,by simp⟩

@[simp] theorem empty_mem (I : Finset (Fin n)) : ∅ ∈ family I :=
  mem_family.mpr (valid_empty I)

theorem family_nonempty (I : Finset (Fin n)) : (family I).Nonempty :=
  ⟨∅,empty_mem I⟩

namespace Valid

theorem sub (h : Valid I M) (hs : M' ⊆ M) : Valid I M' :=
  ⟨fun e he => h.ordered e (hs he),fun e he => h.inside e (hs he),
    fun _ hx _ hy => h.separate (hs hx) (hs hy)⟩

theorem mono (h : Valid I M) (hs : I ⊆ J) : Valid J M :=
  ⟨h.ordered,fun e he => (h.inside e he).trans hs,h.separate⟩

theorem covered (h : Valid I M) : vertices M ⊆ I := by
  intro i hi
  obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
  exact h.inside e he hi

theorem count (h : Valid I M) : (vertices M).card = 2*M.card := by
  rw [vertices,card_biUnion h.separate]
  have hk (e) (he : e ∈ M) : (ends e).card = 2 := by
    simp [ends,(h.ordered e he).ne]
  rw [sum_congr rfl hk,sum_const,smul_eq_mul,mul_comm]

theorem size (h : Valid I M) : 2*M.card ≤ I.card :=
  h.count.symm.trans_le (card_le_card h.covered)

theorem unique (h : Valid I M) (he : e ∈ M) (he' : e' ∈ M)
    (hi : i ∈ ends e) (hi' : i ∈ ends e') : e = e' :=
  Classical.byContradiction fun hn => disjoint_left.mp (h.separate he he' hn) hi hi'

theorem remove (h : Valid I M) (he : e ∈ M) :
    Valid (I \ ends e) (M.erase e) := by
  have hm := h.sub (erase_subset e M)
  refine ⟨hm.ordered,?_,hm.separate⟩
  intro e' he' i hi
  have hk := mem_erase.mp he'
  exact mem_sdiff.mpr ⟨hm.inside _ he' hi,fun hu => hk.1 (h.unique hk.2 he hi hu)⟩

theorem unused (h : Valid (I \ ends e) M) : e ∉ M := by
  intro he
  have hi : e.1 ∈ ends e := by simp [ends]
  exact (mem_sdiff.mp (h.inside e he hi)).2 hi

theorem add (h : Valid (I \ ends e) M) (ho : e.1 < e.2) (he : ends e ⊆ I) :
    Valid I (insert e M) := by
  have hm := h.mono (sdiff_subset : I \ ends e ⊆ I)
  have hd (e') (he' : e' ∈ M) : Disjoint (ends e') (ends e) :=
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp (h.inside e' he' hi)).2
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact ho
    exact hm.ordered _ hd
  · intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact he
    exact hm.inside _ hd
  intro x hx y hy hxy
  rcases mem_insert.mp hx with rfl|hxx <;> rcases mem_insert.mp hy with rfl|hyy
  · exact (hxy rfl).elim
  · exact (hd _ hyy).symm
  · exact hd _ hxx
  exact hm.separate hxx hyy hxy

end Valid

end Matching

end FengWangKac.Boltzmann
