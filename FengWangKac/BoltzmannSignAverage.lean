import FengWangKac.SharpRosenthalCuts
import FengWangKac.SharpSmoothGhostSwap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Uniform averages over the finite cube of signs -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

def avg (f : Mask n → ℝ) := ∑ z, cutWeight n * f z

theorem weight_sum (n : ℕ) : ∑ _ : Mask n, cutWeight n = 1 := cutWeight_sum n

theorem avg_const (n : ℕ) (c : ℝ) : avg (fun _ : Mask n => c) = c := by
  rw [avg,← sum_mul,weight_sum,one_mul]

theorem avg_mono {f g : Mask n → ℝ} (h : ∀ z, f z ≤ g z) : avg f ≤ avg g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (cutWeight_pos n).le

theorem avg_le {f : Mask n → ℝ} (h : ∀ z, f z ≤ C) : avg f ≤ C :=
  (avg_mono (g := fun _ => C) h).trans_eq (avg_const _ _)

theorem avg_add (f g : Mask n → ℝ) :
    avg (fun z => f z + g z) = avg f + avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_mul (c : ℝ) (f : Mask n → ℝ) :
    avg (fun z => c * f z) = c * avg f := by
  simp only [avg,mul_sum,mul_left_comm (cutWeight n) c]

theorem avg_comm (f : Mask n → Mask N → ℝ) :
    avg (fun z => avg (f z)) = avg (fun w => avg (fun z => f z w)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (cutWeight n) (cutWeight N)]

theorem avg_perm (f : Mask n → ℝ) (e : Equiv.Perm (Mask n)) :
    avg (fun z => f (e z)) = avg f := Equiv.sum_comp e (fun z => cutWeight n * f z)

theorem avg_flip (f : Mask n → ℝ) (i : Fin n) :
    avg f = avg (fun z => (f z + f (Sharp.Ghost.flip i z))/2) := by
  simp_rw [div_eq_inv_mul]
  rw [avg_mul,avg_add,avg_perm]
  ring

theorem exp_avg (f : Mask n → ℝ) : exp (avg f) ≤ avg (fun z => exp (f z)) :=
  convexOn_exp.map_sum_le (fun _ _ => (cutWeight_pos n).le) (weight_sum n)
    (fun _ _ => Set.mem_univ _)

theorem cosh_step {x y : ℝ} :
    (exp (x+y) + exp (x-y))/2 ≤ exp (x+y^2/2) := by
  rw [exp_add,sub_eq_add_neg,exp_add,← mul_add,mul_div_assoc,← Real.cosh_eq,exp_add]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (exp_pos _).le

end FengWangKac.Boltzmann.Sums
