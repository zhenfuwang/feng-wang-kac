import FengWangKac.BoltzmannDimerContraction

/-! # Decay of cycle integrals above the dimension of a cell partition -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

variable [IsProbabilityMeasure μ]

theorem Cells.iterate (P : D.Cells μ δ ι) (h : D.RowBound μ) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (j : ℕ) : D.cycle μ j ≤ (1-δ/2)^j * D.cycle μ 0 + Fintype.card ι := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ j ih =>
    refine (P.contract_cycle h hd hu j).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1-δ/2))
      (le_refl _)).trans_eq ?_
    rw [pow_succ]
    ring

theorem geometric_decay (hd : 0 < δ) (hu : δ ≤ 1) (j : ℕ) :
    (1-δ/2)^j ≤ 2/(((j:ℝ)+1)*δ) := by
  have h : 1-δ/2 ≤ exp (-(δ/2)) := by linarith only [add_one_le_exp (-(δ/2))]
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ 1-δ/2) h j).trans ?_
  rw [← exp_nat_mul,mul_neg,exp_neg,inv_eq_one_div]
  rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [hu,add_one_le_exp ((j:ℝ)*(δ/2))]

def level (j : ℕ) := 1 + log ((j:ℝ)+1)

theorem level_ge (j : ℕ) : 1 ≤ level j :=
  le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg j)))

theorem level_pos (j : ℕ) : 0 < level j := zero_lt_one.trans_le (level_ge _)

theorem level_exp (j : ℕ) : exp (level j) = exp 1 * ((j:ℝ)+1) := by
  rw [level,exp_add,exp_log (by positivity)]

theorem decay_level (j : ℕ) :
    (1-exp (-(level j/2))/2)^j ≤ 16 * exp 1 / level j ^ 2 := by
  have hp := level_pos j
  have hu := exp_le_one_iff.mpr (by linarith : -(level j/2) ≤ 0)
  refine (geometric_decay (exp_pos _) hu j).trans ?_
  have he := Real.pow_div_factorial_le_exp (level j/2) (by positivity) 2
  norm_num at he
  have eq : exp 1 * (((j:ℝ)+1) * exp (-(level j/2))) = exp (level j/2) := by
    rw [← mul_assoc,← level_exp,← exp_add,show level j + -(level j/2) = level j/2 by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc 16,eq]
  linarith only [he]

theorem Cells.cycle_bound (j : ℕ) (P : D.Cells μ (exp (-(level j/2))) ι)
    (h : D.RowBound μ) :
    D.cycle μ j ≤ 16 * exp 1 / level j ^ 2 * D.cycle μ 0 + Fintype.card ι := by
  have hu := exp_le_one_iff.mpr (by linarith [level_pos j] : -(level j/2) ≤ 0)
  exact (P.iterate h (exp_pos _).le hu j).trans
    (add_le_add (mul_le_mul_of_nonneg_right (decay_level j) (D.cycle_nonneg μ _)) le_rfl)

end Dimer

end Matching

end FengWangKac.Boltzmann
