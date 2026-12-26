import FengWangKac.SharpRosenthalSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# An exact average over all cuts

For any ordered pair of distinct labels, one quarter of the subsets
contain the first label and omit the second. This gives a direct
decoupling argument with no parity restriction on the particle count.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} {m r : ℕ}

def offDiagonal (H : α × α → ℝ) (X : Fin m → α) :=
  ∑ i, ∑ j ∈ univ.erase i, H (X i,X j)

def cuts (m : ℕ) := (univ : Finset (Fin m)).powerset

def cutWeight (m : ℕ) := ((cuts m).card : ℝ)⁻¹

theorem cutWeight_pos (m : ℕ) : 0 < cutWeight m := by
  have h : 0 < (cuts m).card := card_pos.mpr ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  unfold cutWeight
  positivity

theorem cutWeight_sum (m : ℕ) : ∑ _s ∈ cuts m, cutWeight m = 1 := by
  have hp : 0 < (cuts m).card := card_pos.mpr ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  rw [sum_const,nsmul_eq_mul,cutWeight,mul_inv_cancel₀ (by positivity)]

private theorem quarter {i j : Fin m} (hij : j ≠ i) (z : ℝ) :
    ∑ s ∈ cuts m, cutWeight m * (if i ∈ s ∧ j ∉ s then 4 * z else 0) = z := by
  let t := (univ.erase i).erase j
  have hj : j ∉ t := notMem_erase _ _
  have hi : i ∉ t := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have hi' : i ∉ insert j t := by simp [hi,hij.symm]
  have hu : cuts m = (insert i (insert j t)).powerset := by
    unfold cuts t
    rw [insert_erase (mem_erase.mpr ⟨hij,mem_univ _⟩),insert_erase (mem_univ _)]
  conv_rhs => rw [← one_mul z,← cutWeight_sum m,sum_mul]
  rw [hu,sum_powerset_insert hi',sum_powerset_insert hj,sum_powerset_insert hj,
    sum_powerset_insert hi',sum_powerset_insert hj]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hi₁ : i ∉ s := fun h => hi (mem_powerset.mp hs h)
  have hj₁ : j ∉ s := fun h => hj (mem_powerset.mp hs h)
  simp [hi₁,hj₁,hij,hij.symm]
  ring

private theorem split_expand (H : α × α → ℝ) (s : Finset (Fin m)) (X : Fin m → α) :
    4 * splitSum H s X =
      ∑ i, ∑ j ∈ univ.erase i, if i ∈ s ∧ j ∉ s then 4 * H (X i,X j) else 0 := by
  unfold splitSum
  rw [mul_sum]
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro i _ hn
    exact (hn (mem_univ _)).elim
  · intro i _ hn
    simp [hn]
  · intro i hi _
    have h : (univ.erase i).filter (fun j => i ∈ s ∧ j ∉ s) = sᶜ := by
      ext j
      by_cases hj : j = i
      · simp [hj,hi]
      simp [hi,hj]
    rw [mul_sum,← sum_filter (fun j => i ∈ s ∧ j ∉ s),h]

theorem cut_identity (H : α × α → ℝ) (X : Fin m → α) :
    (∑ s ∈ cuts m, cutWeight m * (4 * splitSum H s X)) = offDiagonal H X := by
  simp_rw [split_expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j hj => quarter (mem_erase.mp hj).1 _

end FengWangKac.Sharp.Rosenthal
