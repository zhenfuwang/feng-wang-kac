import FengWangKac.SharpPairData

/-!
# Pointwise control of exceptional rows

For a column density b at least one half the entropy relative to a/b
absorbs the logarithm. The remaining low columns cost one negative
logarithm. Both bounds hold when the density or the reference vanishes.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

theorem exceptional_point {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : a * b = 0 → s = 0) :
    Λ s (a*b) ≤ 2 * Λ s a + 6 * a * Λ b 1 +
      (if ordinary b then 0 else s * minusLog b) := by
  have hn := lambda_pos_ref hb one_pos
  rcases ha.eq_or_lt with h|ha
  · rw [← h,hz (by rw [← h,zero_mul])]
    simp [Λ]
  rcases hb.eq_or_lt with h|hb
  · rw [← h,hz (by rw [← h,mul_zero])]
    simp [Λ]
    linarith
  have hl := lambda_pos_ref hs ha
  by_cases h : 1/2 ≤ b
  · have he : b + b⁻¹ - 2 ≤ 6 * Λ b 1 := by
      have ht := exp_Y hb.le
      rw [Y,if_pos h,exp_neg,exp_log hb] at ht
      linarith
    have h₀ : Λ s (a*b) + Λ s (a/b) = 2 * Λ s a + a * (b + b⁻¹ - 2) := by
      rcases hs.eq_or_lt with e|hs'
      · simp only [← e,Λ,zero_mul,div_eq_mul_inv]
        ring
      unfold Λ
      rw [log_div hs'.ne' (mul_pos ha hb).ne',log_div hs'.ne' (div_pos ha hb).ne',
        log_mul ha.ne' hb.ne',log_div ha.ne' hb.ne',log_div hs'.ne' ha.ne',div_eq_mul_inv a b]
      ring
    have hc := mul_le_mul_of_nonneg_left he ha.le
    have ht := lambda_pos_ref hs (div_pos ha hb)
    have hx : 0 ≤ minusLog b := le_max_left _ _
    split <;> nlinarith only [hc,h₀,ht,mul_nonneg hs hx]
  have he : Λ s (a*b) = Λ s a + s * (-log b) + a * (b - 1) := by
    rcases hs.eq_or_lt with e|hs'
    · simp only [← e,Λ,zero_mul]; ring
    unfold Λ
    rw [log_div hs'.ne' (mul_pos ha hb).ne',log_mul ha.ne' hb.ne',log_div hs'.ne' ha.ne']
    ring
  rw [if_neg (show ¬ ordinary b from fun h' => h h'.1)]
  have hd : -log b ≤ minusLog b := le_max_right _ _
  linarith only [he,hl,mul_le_mul_of_nonneg_left hd hs,mul_nonneg ha.le hn,
    mul_nonpos_of_nonneg_of_nonpos ha.le (show b - 1 ≤ 0 by linarith [lt_of_not_ge h])]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

namespace Data

theorem meas_bad (h : Data μ a b m A θ) : MeasurableSet (bad a) :=
  (h.meas_a measurableSet_Icc).compl

theorem positive (h : Data μ a b m A θ) : 0 < A := zero_lt_one.trans_le h.budget

theorem int_info_nonneg (h : Data μ a b m A θ) :
    ∀ᵐ z ∂μ.prod μ, 0 ≤ info a b z :=
  h.zeros.mono fun z hz => lambda_nonneg (h.nonneg_b z)
    (mul_nonneg (h.nonneg_a z.1) (h.nonneg_a z.2)) hz

theorem row_nonneg (h : Data μ a b m A θ) :
    ∀ᵐ z ∂μ.prod μ, 0 ≤ row a b z :=
  h.zeros.mono fun z hz => lambda_nonneg (h.nonneg_b z) (h.nonneg_a z.1)
    (fun ha => hz (by rw [ha,zero_mul]))

theorem info_swap (h : Data μ a b m A θ) (z : α × α) :
    info a b z.swap = info a b z := by
  rcases z with ⟨x,y⟩
  simp only [info,Prod.swap_prod_mk,h.symm y x,mul_comm (a y)]

end Data
end FengWangKac.Sharp.Pair
