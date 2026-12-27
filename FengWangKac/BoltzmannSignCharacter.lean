import FengWangKac.BoltzmannSignCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Characters of sign configurations and their exponential factors -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

open scoped symmDiff

structure Character (f : Mask n → ℝ) : Prop where
  values : ∀ x, f x = 1 ∨ f x = -1
  translate : ∀ x y, f (x ∆ y) = f x * f y

variable {f g : Mask n → ℝ}

theorem char_one (n : ℕ) : Character (fun _ : Mask n => 1) :=
  ⟨fun _ => Or.inl rfl,fun _ _ => by norm_num⟩

theorem char_sign (i : Fin n) : Character (sign i) where
  values x := by unfold sign; split <;> simp
  translate x y := by
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [sign,mem_symmDiff,hx,hy]

theorem Character.mul (hf : Character f) (hg : Character g) :
    Character (fun x => f x * g x) where
  values x := by
    rcases hf.values x with h|h <;> rcases hg.values x with e|e <;> simp [h,e]
  translate x y := by rw [hf.translate,hg.translate]; ring

theorem Character.avg_nonneg (hf : Character f) : 0 ≤ avg f := by
  by_cases h : ∀ x, f x = 1
  · rw [funext h,avg_const]
    exact zero_le_one
  push Not at h
  obtain ⟨y,hy⟩ := h
  have he := avg_perm f (Sums.translate y)
  change avg (fun x => f (x ∆ y)) = avg f at he
  simp_rw [hf.translate,(hf.values y).resolve_left hy, mul_comm (f _) (-1),avg_mul] at he
  linarith only [he]

theorem Character.factor (hf : Character f) (a : ℝ) (x : Mask n) :
    exp (a*f x) = cosh a + sinh a * f x := by
  rw [cosh_eq,sinh_eq]
  rcases hf.values x with h|h <;> rw [h] <;> simp only [mul_one,mul_neg_one] <;> ring

end FengWangKac.Boltzmann.Sums
