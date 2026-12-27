import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Exponential tangent errors under a common lower bound on both exponents -/

noncomputable section
open Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann


variable {x y c : ℝ}

theorem exp_tangent (x y : ℝ) : exp (-x)*(1-(y-x)) ≤ exp (-y) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [← exp_add,show -x+(x-y) = -y by ring] at h
  exact le_trans (le_of_eq (by ring)) h

theorem exp_decrease (hx : c ≤ x) (hy : x ≤ y) :
    exp (-x)-exp (-y) ≤ exp (-c)*(y-x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hx))
    (sub_nonneg.mpr hy))
  linarith only [exp_tangent x y]

theorem exp_floor_lipschitz (hx : c ≤ x) (hy : c ≤ y) :
    |exp (-x)-exp (-y)| ≤ exp (-c)*|y-x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_decrease hx h
  rw [abs_sub_comm,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
    (neg_le_neg h))),abs_of_nonneg (sub_nonneg.mpr h)]
  exact exp_decrease hy h

theorem exp_second_error (hx : c ≤ x) (hy : c ≤ y) :
    |exp (-y)-exp (-x)+exp (-x)*(y-x)| ≤ exp (-c)*(y-x)^2 := by
  rw [abs_of_nonneg (by linarith only [exp_tangent x y] :
    0 ≤ exp (-y)-exp (-x)+exp (-x)*(y-x))]
  have h := mul_le_mul_of_nonneg_right (exp_floor_lipschitz hx hy) (abs_nonneg (y-x))
  rw [← abs_mul,mul_assoc,← sq,sq_abs] at h
  linarith only [(le_abs_self _).trans h,exp_tangent y x]

end FengWangKac.Boltzmann
