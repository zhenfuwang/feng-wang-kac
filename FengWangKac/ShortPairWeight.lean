import FengWangKac.ShortPairBasic

/-!
# Weighted Young inequality for Gaussian kernel differences

The fourth velocity power is absorbed by a Gaussian at twice the heat
time. Its numerical price depends only on the time horizon. All dependence
on the logarithmic score stays in the weighted square term.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortPair

open ShortHeat

variable {s T c : ℝ}

def weightConstant (T : ℝ) := 14 * (2 * (1 + 24*T)) ^ 2 * spread

theorem weightConstant_pos (hT : 0 < T) : 0 < weightConstant T := by
  have := spread_pos
  unfold weightConstant
  positivity

private theorem scale_sq (hs : 0 < s) (z : Velocity) :
    scale s z ^ 2 ≤ 14 / s * exp (‖z‖^2 / (24*s)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  unfold scale
  have he : (1 / √s) ^ 2 = 1 / s := by rw [div_pow,one_pow,sq_sqrt hs.le]
  have hh : (1/√s + ‖z‖ / (2*s)) ^ 2 ≤ 2 * (1/s + (‖z‖ / (2*s))^2) := by
    rw [← he]
    linarith only [sq_nonneg (1/√s - ‖z‖ / (2*s))]
  apply hh.trans
  rw [show (‖z‖ / (2*s))^2 = 12/s * (‖z‖^2 / (24*s)) / 2 by field_simp; ring]
  field_simp
  linarith [sq_nonneg ‖z‖]

private theorem bracket_transfer (hs : 0 < s) (ht : s ≤ T) (x y : Velocity) :
    bracket y ^ 2 ≤ 2 * (1 + 24*T) * bracket x ^ 2 * exp (‖x-y‖^2 / (24*s)) := by
  have hT := hs.trans_le ht
  let u := ‖x-y‖^2 / (24*s)
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : 1 + ‖x-y‖^2 ≤ (1 + 24*T) * exp u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    have h₂ : 24*s*u = ‖x-y‖^2 := by unfold u; field_simp
    linarith [mul_le_mul_of_nonneg_right ht hu]
  have h₂ := sum_sq y x
  rw [norm_sub_rev] at h₂
  have hx : 0 < bracket x := bracket_pos _
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 2 * bracket x ^ 2)).trans_eq (by unfold u; ring))
  rw [bracket_sq,bracket_sq]
  linarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖x-y‖)]

theorem scale_kernel_bound (hs : 0 < s) (ht : s ≤ T) (x y : Velocity) :
    scale s (x-y) ^ 2 * bracket y ^ 4 * kernel s (x-y) ≤
      weightConstant T / s * bracket x ^ 4 * kernel (2*s) (x-y) := by
  have hy := bracket_pos y
  have h := pow_le_pow_left₀ (sq_nonneg _) (bracket_transfer hs ht x y) 2
  rw [← pow_mul] at h
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (scale_sq hs (x-y)) h
    (by positivity) (by positivity)) (kernel_pos hs (x-y)).le).trans_eq ?_
  let u := ‖x-y‖^2 / (24*s)
  have he : exp u ^ 2 * exp (-‖x-y‖^2 / (8*s)) * exp u = 1 := by
    rw [sq, ← exp_add, ← exp_add, ← exp_add]
    unfold u
    convert Real.exp_zero using 2
    ring
  rw [kernel_split hs,weightConstant,← mul_one (14 * (2 * (1 + 24 * T)) ^ 2 * spread),
    ← he]
  unfold u
  ring

private theorem young {a b w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    a * b ≤ c * (b ^ 2 / w ^ 4) + a ^ 2 / c * w ^ 4 := by
  field_simp
  linarith [sq_nonneg (c*b - a*w^4),sq_nonneg (c*b),sq_nonneg (a*w^4)]

theorem kernel_young (hc : 0 < c) (hs : 0 < s) (ht : s ≤ T) (x y : Velocity) (q b : ℝ) :
    q * (scale s (x-y) * kernel s (x-y)) * b ≤
      c * (kernel s (x-y) * (b ^ 2 / bracket y ^ 4)) +
      (weightConstant T / c / s * q ^ 2 * bracket x ^ 4) * kernel (2*s) (x-y) := by
  rw [show q * (scale s (x-y) * kernel s (x-y)) * b =
    q * scale s (x-y) * b * kernel s (x-y) by ring]
  refine (mul_le_mul_of_nonneg_right (young hc (bracket_pos y)) (kernel_pos hs _).le).trans ?_
  rw [add_mul]
  rw [mul_assoc c,mul_comm _ (kernel s (x-y))]
  apply add_le_add le_rfl
  calc
    _ = q^2 / c * (scale s (x-y) ^ 2 * bracket y ^ 4 * kernel s (x-y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_kernel_bound hs ht x y) (by positivity)
    _ = _ := by ring

end FengWangKac.ShortPair
