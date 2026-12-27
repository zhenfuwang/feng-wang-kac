import FengWangKac.BoltzmannSignAverage

/-! # Exponential bounds for a linear sum of independent symmetric signs -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

def sign (i : Fin n) (z : Mask n) : ℝ := if i ∈ z then -1 else 1

theorem sign_sq (i : Fin n) (z : Mask n) : sign i z ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

theorem term_eq (u : Fin n → ℝ) (i : Fin n) (z : Mask n) : term u i z = sign i z * u i := by
  by_cases hi : i ∈ z <;> simp [term,sign,hi]

theorem partial_eq (u : Fin n → ℝ) (I : Finset (Fin n)) (z : Mask n) :
    partialSum u I z = ∑ i ∈ I, sign i z * u i := by simp only [partialSum,term_eq]

theorem sign_linear (u : Fin n → ℝ) (I : Finset (Fin n)) (t : ℝ) :
    avg (fun z => exp (t * partialSum u I z)) ≤ exp (t^2/2 * ∑ i ∈ I, u i ^ 2) := by
  induction I using Finset.induction_on with
  | empty => simp [partialSum,avg_const]
  | @insert i I hi ih =>
    rw [avg_flip _ i,sum_insert hi,mul_add,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (exp_pos _).le)
    rw [← avg_mul]
    apply avg_mono
    intro z
    have ha (w : Mask n) : partialSum u (insert i I) w = term u i w + partialSum u I w :=
      sum_insert hi
    rw [ha,ha,term_flip,partial_flip u hi,add_comm (term u i z),
      add_comm (-term u i z),← sub_eq_add_neg,mul_add,mul_sub]
    refine (cosh_step (x := t*partialSum u I z) (y := t*term u i z)).trans_eq ?_
    rw [← exp_add,term_eq,mul_pow,mul_pow,sign_sq]
    ring_nf

theorem sign_linear_sum (u : Fin n → ℝ) (I : Finset (Fin n)) (t : ℝ) :
    avg (fun z => exp (t * ∑ i ∈ I, sign i z * u i)) ≤ exp (t^2/2 * ∑ i ∈ I, u i ^ 2) := by
  simpa only [partial_eq] using sign_linear u I t

end FengWangKac.Boltzmann.Sums
