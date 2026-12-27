import FengWangKac.BoltzmannMatchingEndpoint

/-! # Identities for the mass of matchings containing a specified edge -/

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

theorem edge_mass (ho : e.1 < e.2) (he : ends e ⊆ I) (w : Fin n × Fin n → ℝ) :
    (∑ M ∈ family I, if e ∈ M then ∏ d ∈ M, w d else 0) =
      w e * partition (I \ ends e) w := by
  rw [← sum_filter,partition,Finset.mul_sum]
  refine sum_bij (fun M _ => M.erase e) ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨h,h'⟩ := mem_filter.mp hM
    exact mem_family.mpr ((mem_family.mp h).remove h')
  · intro M hM M' hM' heq
    dsimp only at heq
    rw [← insert_erase (mem_filter.mp hM).2,heq,insert_erase (mem_filter.mp hM').2]
  · intro M hM
    have hv := mem_family.mp hM
    exact ⟨insert e M,mem_filter.mpr ⟨mem_family.mpr (hv.add ho he),mem_insert_self _ _⟩,
      erase_insert hv.unused⟩
  · intro M hM
    exact (mul_prod_erase _ _ (mem_filter.mp hM).2).symm

theorem free_mass (i : Fin n) (I : Finset (Fin n)) (w : Fin n × Fin n → ℝ) :
    (∑ M ∈ family I, if i ∉ vertices M then ∏ d ∈ M, w d else 0) = partition (I.erase i) w := by
  have he : (family I).filter (fun M => i ∉ vertices M) = family (I.erase i) := by
    ext M
    rw [mem_filter,mem_family,mem_family]
    refine ⟨fun h => h.1.drop h.2,fun h => ⟨h.mono (erase_subset _ _),?_⟩⟩
    exact fun hi => (mem_erase.mp (h.covered hi)).1 rfl
  rw [← sum_filter,he,partition]

theorem Valid.split_mass (h : Valid I M) (i : Fin n) (x : ℝ) :
    x = (if i ∉ vertices M then x else 0) +
      ∑ j ∈ I.erase i, if link i j ∈ M then x else 0 := by
  by_cases hi : i ∈ vertices M
  · obtain ⟨j,hj,he⟩ := h.partner hi
    rw [if_neg (not_not.mpr hi),zero_add,Finset.sum_eq_single_of_mem j hj,if_pos he]
    intro k _ hk
    exact if_neg (fun he' => hk (h.partner_unique he' he))
  rw [if_pos hi,Finset.sum_eq_zero,add_zero]
  intro j _
  exact if_neg (fun hj => hi (mem_biUnion.mpr ⟨link i j,hj,by simp [link_ends]⟩))

theorem ends_pair (hi : i ∈ I) (hj : j ∈ I.erase i) : ends (link i j) ⊆ I := by
  rw [link_ends]
  exact insert_subset hi (singleton_subset_iff.mpr (mem_erase.mp hj).2)

end Matching

end FengWangKac.Boltzmann
