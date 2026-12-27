import FengWangKac.BoltzmannPacketCorollary

/-! # Classifying matchings by the partner of a distinguished endpoint -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}

def link (i j : Fin n) : Fin n × Fin n := (min i j,max i j)

theorem link_order (h : i ≠ j) : (link i j).1 < (link i j).2 := by
  rcases lt_or_gt_of_ne h with h|h
  · simpa [link,min_eq_left h.le,max_eq_right h.le]
  simpa [link,min_eq_right h.le,max_eq_left h.le]

theorem link_ends (i j : Fin n) : ends (link i j) = {i,j} := by
  rcases le_total i j with h|h
  · simp [link,ends,min_eq_left h,max_eq_right h]
  rw [link,ends,min_eq_right h,max_eq_left h]
  exact pair_comm _ _

theorem link_comm (i j : Fin n) : link i j = link j i := by
  rw [link,link,min_comm,max_comm]

theorem link_inj (i : Fin n) : Function.Injective (link i) := by
  intro j k he
  have hh := congrArg ends he
  rw [link_ends,link_ends] at hh
  by_cases hj : j = i
  · subst j
    have hk : k ∈ ({i,i} : Finset (Fin n)) := hh.symm ▸ by simp
    simpa using (show k = i from by simpa using hk).symm
  have hk : j ∈ ({i,k} : Finset (Fin n)) := hh ▸ by simp
  simpa [hj] using hk

theorem Valid.partner (h : Valid I M) (hi : i ∈ vertices M) :
    ∃ j ∈ I.erase i, link i j ∈ M := by
  obtain ⟨⟨j,k⟩,he,hv⟩ := mem_biUnion.mp hi
  have hjk : j < k := h.ordered _ he
  have hh := h.inside _ he
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl
  · refine ⟨k,mem_erase.mpr ⟨hjk.ne',hh (by simp [ends])⟩,?_⟩
    simpa only [link,min_eq_left hjk.le,max_eq_right hjk.le] using he
  · refine ⟨j,mem_erase.mpr ⟨hjk.ne,hh (by simp [ends])⟩,?_⟩
    simpa only [link,min_eq_right hjk.le,max_eq_left hjk.le] using he

theorem Valid.partner_unique (h : Valid I M) (hj : link i j ∈ M) (hk : link i k ∈ M) :
    j = k :=
  link_inj i (h.unique (i := i) hj hk (by simp [link_ends]) (by simp [link_ends]))

theorem Valid.drop (h : Valid I M) (hi : i ∉ vertices M) : Valid (I.erase i) M := by
  refine ⟨h.ordered,?_,h.separate⟩
  intro e he j hj
  exact mem_erase.mpr ⟨fun heq => hi (heq ▸ mem_biUnion.mpr ⟨e,he,hj⟩),h.inside e he hj⟩

end Matching

end FengWangKac.Boltzmann
