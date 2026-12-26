import FengWangKac.SharpSmoothEntropyScalar

/-!
# Scalar entropy inequalities for the two-particle estimate

We work with finite real densities. Every use of the two-argument
remainder with a zero reference will have zero density there as well.
-/

noncomputable section
open Real Set

namespace FengWangKac.Sharp.Pair

def Λ (s t : ℝ) := s * log (s / t) - s + t

def ordinary (a : ℝ) := a ∈ Icc (1 / 2 : ℝ) 2

def Y (a : ℝ) := if 1 / 2 ≤ a then -log a else 0

def minusLog (a : ℝ) := max 0 (-log a)

def clip (u : ℝ) := max (-1) (min 1 u)

variable {s t a b : ℝ}

theorem lambda_one (s : ℝ) : Λ s 1 = entropyRemainder s := by
  simp only [Λ,entropyRemainder,div_one]

theorem lambda_scale (s : ℝ) (ht : 0 < t) : Λ s t = t * entropyRemainder (s / t) := by
  unfold Λ entropyRemainder
  field_simp

theorem lambda_pos_ref (hs : 0 ≤ s) (ht : 0 < t) : 0 ≤ Λ s t := by
  rw [lambda_scale _ ht]
  exact mul_nonneg ht.le (entropyRemainder_nonneg (div_nonneg hs ht.le))

theorem lambda_nonneg (hs : 0 ≤ s) (ht : 0 ≤ t) (hz : t = 0 → s = 0) : 0 ≤ Λ s t := by
  rcases ht.eq_or_lt with h | h
  · simp [Λ,hz h.symm,h.symm]
  exact lambda_pos_ref hs h

theorem lambda_quadratic (hs : 0 ≤ s) (ht : 0 < t) :
    (s - t)^2 ≤ 2 * (t + s) * Λ s t := by
  have h := entropyRemainder_quadratic (div_nonneg hs ht.le)
  rw [lambda_scale _ ht]
  calc
    _ = t^2 * (s / t - 1)^2 := by field_simp
    _ ≤ t^2 * (2 * (1 + s / t) * entropyRemainder (s/t)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp

theorem lambda_upper (hs : 0 ≤ s) (ht : 0 < t) : t * Λ s t ≤ (s - t)^2 := by
  rw [lambda_scale _ ht,← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left (entropyRemainder_upper (div_nonneg hs ht.le))
    (sq_nonneg t)).trans_eq (by field_simp)

theorem ordinary.pos (h : ordinary a) : 0 < a := (by norm_num : (0:ℝ) < 1 / 2).trans_le h.1

theorem ordinary.square (h : ordinary a) : (a - 1)^2 ≤ 6 * Λ a 1 := by
  rw [lambda_one]
  exact (entropyRemainder_quadratic h.pos.le).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.2]) (entropyRemainder_nonneg h.pos.le))

theorem exceptional (ha : 0 ≤ a) (h : ¬ ordinary a) : 1 + a ≤ 18 * Λ a 1 := by
  rw [lambda_one]
  have he : (1 + a)^2 ≤ 9 * (a - 1)^2 := by
    by_cases hb : 1 / 2 ≤ a
    · have hc := lt_of_not_ge (fun hx => h ⟨hb,hx⟩)
      nlinarith [sq_nonneg (a - 2)]
    · have hc := lt_of_not_ge hb
      nlinarith [sq_nonneg (1 / 2 - a)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + a)
  linarith only [he,entropyRemainder_quadratic ha]

theorem exp_Y (ha : 0 ≤ a) : exp (Y a) ≤ 1 - (a - 1) + 6 * Λ a 1 := by
  rw [lambda_one,Y]
  have hd := entropyRemainder_nonneg ha
  split_ifs with h
  · have hp : 0 < a := by linarith
    rw [exp_neg, exp_log hp]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_inv_cancel₀ hp.ne']
    nlinarith [entropyRemainder_quadratic ha,mul_nonneg (sub_nonneg.mpr h) hd]
  rw [exp_zero]
  linarith [lt_of_not_ge h]

theorem minusLog_square (ha : 0 ≤ a) : a * (minusLog a)^2 ≤ 4 := by
  rcases ha.eq_or_lt with h | h
  · rw [← h,zero_mul]; norm_num
  have hs := Real.sqrt_pos.mpr h
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,log_sqrt ha] at hl
  have hb : minusLog a ≤ 2 * (√a)⁻¹ :=
    max_le (by positivity) (by linarith)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hb 2) ha).trans ?_
  rw [mul_pow,inv_pow,sq_sqrt ha]
  field_simp
  norm_num

theorem large_density (ht : ordinary t) (hs : 8 ≤ s) : s ≤ 5 * Λ s t := by
  have hp : 0 < s := by linarith
  have hq : t ≤ s / 4 := by linarith [ht.2]
  have hd := lambda_pos_ref hp.le ht.pos
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * s / 4)
    (by linarith : 3 * s / 4 ≤ s - t) 2
  apply le_of_mul_le_mul_left _ hp
  nlinarith [lambda_quadratic hp.le ht.pos,mul_le_mul_of_nonneg_right hq hd]

end FengWangKac.Sharp.Pair
