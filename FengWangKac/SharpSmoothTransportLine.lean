import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Supporting lines for powers of centered ratios

Both signs are needed because the deviation of a positive ratio from
one can be negative. The slope parameter is continuous through zero.
-/

noncomputable section
open Real

namespace FengWangKac.Sharp

variable {r x y z : ℝ}

def deviationSlope (r s t : ℝ) := r * |t| ^ (r-1) * s

def deviationOffset (r s t : ℝ) := deviationSlope r s t + (r-1)*|t|^r

theorem deviationSlope_cont (hr : 1 < r) (s : ℝ) : Continuous (deviationSlope r s) :=
  (continuous_const.mul (continuous_id'.abs.rpow_const (fun _ => Or.inr
    (sub_nonneg.mpr hr.le)))).mul continuous_const

theorem deviationOffset_cont (hr : 1 < r) (s : ℝ) : Continuous (deviationOffset r s) :=
  (deviationSlope_cont hr s).add (continuous_const.mul (continuous_id'.abs.rpow_const
    (fun _ => Or.inr (zero_lt_one.trans hr).le)))

private theorem convex_power_bound (hr : 1 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r * x ^ (r-1) * y - (r-1)*x^r ≤ y^r := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow (sub_pos.mpr hr).ne',Real.zero_rpow (zero_lt_one.trans hr).ne',
      mul_zero,zero_mul,mul_zero,sub_zero]
    exact Real.rpow_nonneg hy _
  have ht : -1 ≤ y / x - 1 := by linarith only [div_nonneg hy hx.le]
  have hw := one_add_mul_self_le_rpow_one_add ht hr.le
  rw [show 1 + (y / x - 1) = y / x by ring,Real.div_rpow hy hx.le] at hw
  have he := (le_div_iff₀ (Real.rpow_pos_of_pos hx r)).mp hw
  rw [Real.rpow_sub hx,Real.rpow_one]
  refine le_trans (le_of_eq ?_) he
  field_simp
  ring

private theorem deviation_line (hy : 0 < y) (r s t : ℝ) :
    deviationSlope r s t * x - deviationOffset r s t * y =
      (r * |t| ^ (r-1) * (s * (x/y-1)) - (r-1)*|t|^r) * y := by
  unfold deviationOffset deviationSlope
  field_simp
  ring

theorem deviation_support (hr : 1 < r) (hy : 0 < y) (x : ℝ) {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    deviationSlope r s t * x - deviationOffset r s t * y ≤ |x/y-1|^r * y := by
  have hm : s*(x/y-1) ≤ |x/y-1| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  have hr' := zero_lt_one.trans hr
  rw [deviation_line hy]
  exact mul_le_mul_of_nonneg_right ((sub_le_sub
    (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl).trans
      (convex_power_bound hr (abs_nonneg _) (abs_nonneg _))) hy.le

theorem deviation_of_support (hr : 1 < r) (hy : 0 ≤ y)
    (h : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ t, deviationSlope r s t * x - deviationOffset r s t * y ≤ z) :
    |x/y-1|^r * y ≤ z := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [deviationOffset,deviationSlope,Real.zero_rpow (sub_pos.mpr hr).ne'] using
      h 1 (Or.inl rfl) 0
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*(x/y-1) = |x/y-1| := by
    rcases le_total 0 (x/y-1) with hx | hx
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg hx,one_mul]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos hx,neg_one_mul]⟩
  specialize h s hs (x/y-1)
  rw [deviation_line hy,he] at h
  have hw : |x/y-1|^(r-1) * |x/y-1| = |x/y-1|^r := by
    rw [← Real.rpow_add_one' (abs_nonneg _) (show r-1+1 ≠ 0 by linarith),sub_add_cancel]
  rw [mul_assoc r,hw] at h
  linarith only [h]

end FengWangKac.Sharp
