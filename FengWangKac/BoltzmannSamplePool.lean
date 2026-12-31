import FengWangKac.BoltzmannRestartChaos
import FengWangKac.BoltzmannPool

/-! # The four squared arrays as an average over independent exchanges -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Sample
open Sums Sharp Sharp.Rosenthal Sharp.Ghost

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}


def squares (H : α × α → ℝ) (X : Fin n → α) :=
  Sums.pairSum (fun p => H p ^ 2) X

theorem flip_mem (m : Mask n) (i j : Fin n) :
    j ∈ Sharp.Ghost.flip i m ↔ (j ∈ m ∧ j ≠ i) ∨ (j = i ∧ j ∉ m) := by
  change j ∈ m ∆ {i} ↔ _
  simp [Finset.mem_symmDiff]

theorem four (H : α × α → ℝ) (Z : Copies n α) (h : i ≠ j) :
    avg (fun m => H (mix m Z.1 Z.2 i,mix m Z.1 Z.2 j) ^ 2) = poolEntry H Z i j / 4 := by
  rw [avg_flip _ i,avg_flip _ j]
  refine (show _ = avg (fun _ : Mask n => poolEntry H Z i j / 4) from ?_).trans
    (avg_const _ _)
  refine congrArg avg (funext fun m => ?_)
  by_cases hi : i ∈ m <;> by_cases hj : j ∈ m <;>
    simp [mix,flip_mem,hi,hj,h,h.symm,poolEntry] <;> ring

theorem pool_pairs (hs : ∀ x y, H (x,y) = H (y,x)) (Z : Copies n α) :
    pool H Z = 2 * pairs (poolEntry H Z) := by
  let A := fun i j => if i ≠ j then poolEntry H Z i j else 0
  have hA (i j) : A j i = A i j := by
    by_cases h : i = j
    · subst j; rfl
    unfold A poolEntry
    rw [if_pos h,if_pos (Ne.symm h),hs (Z.1 j) (Z.1 i),hs (Z.1 j) (Z.2 i),
      hs (Z.2 j) (Z.1 i),hs (Z.2 j) (Z.2 i)]
    ring
  rw [show pairs (poolEntry H Z) = pairs A from
    pairs_agree fun i j hij => (if_pos hij.ne).symm,twice_pairs A hA (fun i => by simp [A])]
  rfl

theorem pool_eq (hs : ∀ x y, H (x,y) = H (y,x)) (Z : Copies n α) :
    pool H Z = 8 * avg (fun m => squares H (mix m Z.1 Z.2)) := by
  rw [pool_pairs hs,← sum_edges]
  simp only [squares,Sums.pairSum,← sum_edges,avg,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hh := four H Z (mem_edges.mp he).ne
  simp only [avg] at hh
  rw [← mul_sum,hh]
  ring

end Continuation.Fluctuation.Restart.Sample
end FengWangKac.Boltzmann
