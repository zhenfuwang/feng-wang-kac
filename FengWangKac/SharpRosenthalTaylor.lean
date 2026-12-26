import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The one-step moment bound for a squared norm

Writing w and v for squared norms and z for the cross term makes
the estimate applicable to scalars and to L² without a measurability
assumption on Hilbert-space valued random variables.
-/

noncomputable section
open Real

namespace FengWangKac.Sharp.Rosenthal

variable {w v z : ℝ} {r : ℕ}

def coefficient : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + 6 * (n+1 : ℝ) + 2 * coefficient n

theorem coefficient_pos (n : ℕ) : 0 < coefficient n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [coefficient]; positivity

private theorem step (hw : 0 ≤ w) (hv : 0 ≤ v) (hz : z^2 ≤ w*v) (n : ℕ) :
    (w + 2*z + v)^(n+1) ≤ w^(n+1) + 2 * (n+1:ℝ) * w^n * z +
      coefficient n * (w+v)^n * v := by
  have h : |2*z| ≤ w+v := le_of_sq_le_sq
    (by rw [sq_abs]; nlinarith [sq_nonneg (w-v)]) (add_nonneg hw hv)
  have h₁ : 0 ≤ w + 2*z + v := by linarith only [(abs_le.mp h).1]
  have h₂ : w + 2*z + v ≤ 2*(w+v) := by linarith only [(abs_le.mp h).2]
  induction n with
  | zero => simp [coefficient]
  | succ n ih =>
    have h₃ : w^(n+1) * v ≤ (w+v)^(n+1) * v :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hw (le_add_of_nonneg_right hv) _) hv
    have h₄ : z * (2*z+v) ≤ 3 * ((w+v)*v) := by
      nlinarith [mul_le_mul_of_nonneg_right (show z ≤ w+v by linarith) hv,
        sq_nonneg v]
    have h₅ := mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ 2 * (n+1:ℝ) * w^n by positivity)
    have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw
      (le_add_of_nonneg_right hv) n) (show 0 ≤ 2 * (n+1:ℝ) * (3 * ((w+v)*v)) by positivity)
    have hn := coefficient_pos n
    have h₇ := mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ coefficient n * (w+v)^n * v by positivity)
    rw [pow_succ (w+2*z+v) (n+1),coefficient,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right ih h₁).trans ?_
    simp only [pow_succ]
    simp only [pow_succ] at h₃
    linarith only [h₃,h₅,h₆,h₇]

def jump (r : ℕ) := coefficient (r-1) * 2^(r-1-1)

theorem jump_pos (r : ℕ) : 0 < jump r :=
  mul_pos (coefficient_pos _) (by positivity)

theorem taylor (hr : 0 < r) (hw : 0 ≤ w) (hv : 0 ≤ v) (hz : z^2 ≤ w*v) :
    (w + 2*z + v)^r ≤ w^r + 2 * r * w^(r-1) * z +
      jump r * (w^(r-1)*v + v^r) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.cast_succ,Nat.succ_sub_one]
  refine (step hw hv hz n).trans (add_le_add le_rfl ?_)
  have h := coefficient_pos n
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_pow_le hw hv n) h.le) hv).trans_eq ?_
  rw [jump,Nat.succ_sub_one,pow_succ]
  ring

end FengWangKac.Sharp.Rosenthal
