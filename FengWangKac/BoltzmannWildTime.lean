import FengWangKac.BoltzmannWildDiagonal

/-! # Time change and exact gain minus loss derivative of the Wild expansion -/

noncomputable section
open Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a : ℕ → E} {C x r t L : ℝ}

variable {b : Angular}

def wildSum (a : ℕ → E) (r : ℝ) := ∑' i, wildCoeff r i • a i

omit [CompleteSpace E] in
theorem wildSum_eq (a : ℕ → E) (r : ℝ) :
    wildSum a r = (1-r) • wildSeries a r := by
  simp only [wildSum,wildCoeff,mul_smul,wildSeries,tsum_const_smul'']

theorem wildSum_derivative (ha : ∀ n, ‖a n‖ ≤ C) (hr : r ∈ Ico (0:ℝ) 1) :
    HasDerivAt (wildSum a)
      ((1-r) • (∑' n : ℕ, (((n:ℝ)+1)*r^n) • a (n+1)) - wildSeries a r) r := by
  have hs := wildSeries_derivative ha ((abs_of_nonneg hr.1).trans_lt hr.2)
  rw [funext (wildSum_eq a)]
  simpa only [neg_smul,one_smul,sub_eq_add_neg] using
    ((hasDerivAt_id' r).const_sub 1).fun_smul hs

theorem wild_derivative {G : ℕ → ℕ → E} (hb : b.Cutoff) (ht : 0 ≤ t)
    (ha : ∀ n, ‖a n‖ ≤ C) (hG : ∀ i j, ‖G i j‖ ≤ C)
    (hc : ∀ n : ℕ, ((n:ℝ)+1) • a (n+1) = ∑ i : Fin (n+1), G i.val (n-i.val)) :
    let r := 1-exp (-b.mass*t)
    HasDerivAt (fun s => wildSum a (1-exp (-b.mass*s)))
      (b.mass • ((∑' i, ∑' j, (wildCoeff r i * wildCoeff r j) • G i j) - wildSum a r)) t := by
  intro r
  have hr : r ∈ Ico (0:ℝ) 1 := wild_time hb ht
  have he : HasDerivAt (fun s => 1-exp (-b.mass*s)) (b.mass*(1-r)) t := by
    have h := (((hasDerivAt_id' t).const_mul (-b.mass)).exp.const_sub 1)
    convert h using 1
    unfold r
    ring
  have h := (wildSum_derivative ha hr).scomp t he
  rw [wild_convolution hr hG hc,wildSum_eq a r]
  rw [mul_smul,smul_sub,smul_smul,← sq] at h
  exact h

end FengWangKac.Boltzmann
