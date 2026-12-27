import FengWangKac.BoltzmannMatchingRecursion

/-! # Differentiating the matching sum without dividing by edge weights -/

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

theorem edge_complement_mass (ho : e.1 < e.2) (he : ends e ⊆ I)
    (w : Fin n × Fin n → ℝ) :
    (∑ M ∈ family I, if e ∈ M then ∏ d ∈ M.erase e, w d else 0) =
      partition (I \ ends e) w := by
  rw [← sum_filter,partition]
  refine sum_bij (fun M _ => M.erase e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro M hM
    obtain ⟨h,h'⟩ := mem_filter.mp hM
    exact mem_family.mpr ((mem_family.mp h).remove h')
  · intro M hM M' hM' heq
    dsimp only at heq
    rw [← insert_erase (mem_filter.mp hM).2,heq,insert_erase (mem_filter.mp hM').2]
  intro M hM
  have hv := mem_family.mp hM
  exact ⟨insert e M,mem_filter.mpr ⟨mem_family.mpr (hv.add ho he),mem_insert_self _ _⟩,
    erase_insert hv.unused⟩

theorem differential_partition (w v : Fin n × Fin n → ℝ) :
    (∑ M ∈ family Finset.univ, ∑ e ∈ M, (∏ d ∈ M.erase e, w d) * v e) =
    ∑ e ∈ edges n, partition (Finset.univ \ ends e) w * v e := by
  have he (M : Finset (Fin n × Fin n)) (hM : M ∈ family Finset.univ) :
      (∑ e ∈ M, (∏ d ∈ M.erase e, w d) * v e) =
      ∑ e ∈ edges n, (if e ∈ M then ∏ d ∈ M.erase e, w d else 0) * v e := by
    simp_rw [ite_mul,zero_mul]
    rw [← sum_filter]
    have ht : (edges n).filter (fun e => e ∈ M) = M := by
      ext e
      rw [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_family.mp hM).ordered e h⟩,h⟩⟩
    rw [ht]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_mul,edge_complement_mass (mem_filter.mp he).2 (subset_univ _)]

theorem partition_deriv {W : ℝ → Fin n × Fin n → ℝ}
    (h : ∀ e, HasDerivAt (fun r => W r e) (v e) t) :
    HasDerivAt (fun r => partition Finset.univ (W r))
      (∑ e ∈ edges n, partition (Finset.univ \ ends e) (W t) * v e) t := by
  rw [← differential_partition]
  unfold partition
  refine HasDerivAt.fun_sum fun M _ => ?_
  simpa only [smul_eq_mul] using HasDerivAt.fun_finset_prod
    (u := M) (f := fun e r => W r e) (f' := v) (fun e _ => h e)

end Matching

end FengWangKac.Boltzmann
