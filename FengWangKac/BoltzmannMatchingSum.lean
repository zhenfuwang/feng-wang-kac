import FengWangKac.BoltzmannMatching

/-! # A weighted sum over matchings and its elementary upper and lower bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}

open Finset

def partition (I : Finset (Fin n)) (w : Fin n × Fin n → ℝ) :=
  ∑ M ∈ family I, ∏ e ∈ M, w e

theorem partition_mono (h : ∀ e, 0 ≤ w e) (hI : I ⊆ J) :
    partition I w ≤ partition J w := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun M _ _ => prod_nonneg fun _ _ => h _)
  intro M hM
  exact mem_family.mpr ((mem_family.mp hM).mono hI)

theorem partition_weights (h : ∀ e, 0 ≤ w e) (hv : ∀ e, w e ≤ v e) (I : Finset (Fin n)) :
    partition I w ≤ partition I v :=
  sum_le_sum fun _ _ => prod_le_prod (fun e _ => h e) (fun e _ => hv e)

theorem one_le (I : Finset (Fin n)) (h : ∀ e, 0 ≤ w e) : 1 ≤ partition I w := by
  simpa only [prod_empty] using single_le_sum (f := fun M => ∏ e ∈ M, w e)
    (fun _ _ => prod_nonneg fun _ _ => h _) (empty_mem I)

theorem lower (hM : Valid I M) (h : ∀ e, 0 ≤ w e) :
    ∏ e ∈ M, (1+w e) ≤ partition I w := by
  rw [prod_one_add]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun _ _ => h _)
  intro M' hM'
  exact mem_family.mpr (hM.sub (mem_powerset.mp hM'))

def edges (n : ℕ) := (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2)

theorem edge_sum (w : Fin n × Fin n → ℝ) :
    ∑ e ∈ edges n, w e = pairs fun i j => w (i,j) := by
  rw [edges,sum_filter,Fintype.sum_prod_type]
  rfl

theorem upper (I : Finset (Fin n)) (h : ∀ e, 0 ≤ w e) :
    partition I w ≤ exp (pairs fun i j => w (i,j)) := by
  rw [← edge_sum,Real.exp_sum]
  refine le_trans (b := ∏ e ∈ edges n, (1+w e)) ?_
    (prod_le_prod (fun _ _ => add_nonneg zero_le_one (h _))
      (fun e _ => by rw [add_comm]; exact add_one_le_exp _))
  rw [prod_one_add]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun _ _ => h _)
  intro M hM
  exact mem_powerset.mpr fun e he =>
    mem_filter.mpr ⟨mem_univ e,(mem_family.mp hM).ordered e he⟩

theorem uniform_upper (I : Finset (Fin n)) (hp : 0 ≤ p) :
    partition I (fun _ => p) ≤ exp ((n:ℝ)*(n-1)/2*p) := by
  refine (upper I (fun _ => hp)).trans_eq (congrArg Real.exp ?_)
  have he := pair_projection (n := n) (fun _ => p/2)
  simp only [add_halves,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [he]
  ring

end Matching

end FengWangKac.Boltzmann
