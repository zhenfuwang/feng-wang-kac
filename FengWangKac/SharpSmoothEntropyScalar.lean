import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar entropy comparisons

A square-root estimate gives the weighted quadratic lower bound.
We use this twice, first for the shifted entropy in Section 6, then
for the change between particle laws in Section 7.
-/

noncomputable section
open Real

namespace FengWangKac.Sharp

variable {a b : ℝ}

def entropyRemainder (x : ℝ) := x * log x - x + 1

def shiftedEntropy (x : ℝ) := (1+x) * log ((1+x)/2) - (x-1)

theorem entropyRemainder_lower (ha : 0 ≤ a) :
    (√a - 1)^2 ≤ entropyRemainder a := by
  rcases ha.eq_or_lt with rfl | ha
  · norm_num [entropyRemainder]
  have hs := Real.sqrt_pos.mpr ha
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)) ha.le
  rw [Real.log_inv,Real.log_sqrt ha.le,sub_mul,one_mul,inv_mul_eq_div,
    Real.div_sqrt] at hl
  unfold entropyRemainder
  nlinarith only [hl,Real.sq_sqrt ha.le]

theorem entropyRemainder_nonneg (ha : 0 ≤ a) : 0 ≤ entropyRemainder a :=
  (sq_nonneg _).trans (entropyRemainder_lower ha)

theorem entropyRemainder_quadratic (ha : 0 ≤ a) :
    (a-1)^2 ≤ 2 * (1+a) * entropyRemainder a := by
  have h₁ : (√a + 1)^2 ≤ 2*(1+a) := by nlinarith [Real.sq_sqrt ha,sq_nonneg (√a-1)]
  have h₂ : a-1 = (√a+1)*(√a-1) := by nlinarith [Real.sq_sqrt ha]
  rw [h₂,mul_pow]
  exact mul_le_mul h₁ (entropyRemainder_lower ha) (sq_nonneg _) (by positivity)

theorem entropyRemainder_upper (ha : 0 ≤ a) : entropyRemainder a ≤ (a-1)^2 := by
  rcases ha.eq_or_lt with rfl | ha
  · norm_num [entropyRemainder]
  unfold entropyRemainder
  nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) ha.le]

theorem entropy_small (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ 2) :
    entropyRemainder a ≤ 12 * entropyRemainder b + 6 * ((a-b)^2 / (1+b)) := by
  have he : (a-b)^2 ≤ 3 * ((a-b)^2 / (1+b)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith : 1+b ≤ 3) (sq_nonneg _)
  have hf := mul_le_mul_of_nonneg_right h (entropyRemainder_nonneg hb)
  nlinarith only [entropyRemainder_upper ha,entropyRemainder_quadratic hb,he,hf,
    sq_nonneg ((a-b)-(b-1))]

theorem entropy_large (ha : 0 ≤ a) (hb : 2 ≤ b) (hab : a ≤ 2*b) :
    entropyRemainder a ≤ 50 * entropyRemainder b := by
  have hp : 0 < b := by linarith
  have hc := entropyRemainder_nonneg hp.le
  have hw : b ≤ 12 * entropyRemainder b := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [entropyRemainder_quadratic hp.le,sq_nonneg (b-2),hb,
      mul_le_mul_of_nonneg_right hb hc]
  rcases ha.eq_or_lt with rfl | ha
  · rw [entropyRemainder,zero_mul,sub_zero,zero_add]
    linarith
  have hl := Real.log_le_log ha hab
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  have hx := mul_le_mul (hl.trans (add_le_add
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos zero_lt_two]) le_rfl)) hab
      ha.le (add_nonneg zero_le_one (Real.log_nonneg (by linarith)))
  unfold entropyRemainder at hw ⊢
  linarith only [hx,ha,hw]

end FengWangKac.Sharp
