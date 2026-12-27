import FengWangKac.BoltzmannMatchingIncidence

/-! # Exact recursion for the partition function at one endpoint -/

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

theorem erase_link (I : Finset (Fin n)) (i j : Fin n) :
    I \ ends (link i j) = (I.erase i).erase j := by
  ext k
  simp only [link_ends,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem partition_erase (hi : i ∈ I) (w : Fin n × Fin n → ℝ) :
    partition I w = partition (I.erase i) w +
      ∑ j ∈ I.erase i, w (link i j)*partition ((I.erase i).erase j) w := by
  unfold partition
  calc
    _ = ∑ M ∈ family I, ((if i ∉ vertices M then ∏ e ∈ M, w e else 0) +
        ∑ j ∈ I.erase i, if link i j ∈ M then ∏ e ∈ M, w e else 0) :=
      sum_congr rfl fun _ hM => (mem_family.mp hM).split_mass i _
    _ = _ := by
      rw [sum_add_distrib,free_mass,sum_comm]
      refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j hj => ?_)
      have he := edge_mass (link_order (mem_erase.mp hj).1.symm) (ends_pair hi hj) w
      rw [erase_link] at he
      exact he

theorem partition_insert (hi : i ∉ I) (w : Fin n × Fin n → ℝ) :
    partition (insert i I) w = partition I w +
      ∑ j ∈ I, w (link i j)*partition (I.erase j) w := by
  rw [partition_erase (mem_insert_self i I),erase_insert hi]

theorem partition_empty (w : Fin n × Fin n → ℝ) : partition ∅ w = 1 := by
  have he : family (∅ : Finset (Fin n)) = {∅} := by
    ext M
    rw [Finset.mem_singleton]
    refine ⟨fun h => ?_,fun h => h ▸ empty_mem _⟩
    have hh := (mem_family.mp h).size
    rw [Finset.card_empty] at hh
    exact card_eq_zero.mp (by omega)
  rw [partition,he,sum_singleton,Finset.prod_empty]

theorem partition_delete_le (hi : i ∈ I) (hw : ∀ e, 0 ≤ w e) :
    partition I w ≤ (1+∑ j ∈ I.erase i, w (link i j))*partition (I.erase i) w := by
  rw [partition_erase hi,add_mul,one_mul,Finset.sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_left (partition_mono hw (erase_subset _ _)) (hw _)

end Matching

end FengWangKac.Boltzmann
