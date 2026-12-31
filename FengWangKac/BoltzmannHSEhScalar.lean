import FengWangKac.Basic
import Mathlib.Analysis.MeanInequalities

/-! # Scalar support formula for the positive part of a power -/

noncomputable section
open Real Set
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ}

/-- A Hessian form, with no symmetry assumption. -/
abbrev Hess := Velocity →L[ℝ] Velocity →L[ℝ] ℝ

abbrev Axes := Fin 3 → Velocity

abbrev coeff := Fin 3 → ℝ

/-- Affine support to the convex function `t ↦ (max t 0)^p` at the point `a ≥ 0`. -/
def term (p a t : ℝ) := p * a ^ (p - 1) * t - (p - 1) * a ^ p

theorem term_le (hp : 1 < p) (ha : 0 ≤ a) (t : ℝ) :
    term p a t ≤ (max t 0) ^ p := by
  have hp₀ : 0 < p := one_pos.trans hp
  have hp₁ : 0 < p - 1 := by linarith
  have hc : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hy := Real.young_inequality_of_nonneg (le_max_right t 0) (Real.rpow_nonneg ha (p-1)) hc
  rw [← Real.rpow_mul ha, show (p - 1) * (p / (p - 1)) = p by field_simp] at hy
  have h := mul_le_mul_of_nonneg_left hy hp₀.le
  rw [mul_add, mul_div_cancel₀ _ hp₀.ne',
    show p * (a ^ p / (p / (p - 1))) = (p-1) * a ^ p by field_simp] at h
  unfold term
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ p * a ^ (p - 1) * max t 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    _ = p * (max t 0 * a ^ (p - 1)) := by ring
    _ ≤ _ := h

theorem term_self (hp : 1 < p) (ha : 0 ≤ a) : term p a a = a ^ p := by
  have he : a ^ (p - 1) * a = a ^ p := by
    rcases eq_or_lt_of_le ha with rfl|ha
    · simp [Real.zero_rpow (show p ≠ 0 by linarith)]
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  unfold term
  rw [mul_assoc, he]
  ring

theorem term_max (hp : 1 < p) (t : ℝ) :
    term p (max t 0) t = (max t 0) ^ p := by
  rcases le_total 0 t with h|h
  · rw [max_eq_left h, term_self hp h]
  simp [term, max_eq_right h, Real.zero_rpow (show p - 1 ≠ 0 by linarith),
    Real.zero_rpow (show p ≠ 0 by linarith)]

end FengWangKac.Boltzmann.Fisher.Hessian
