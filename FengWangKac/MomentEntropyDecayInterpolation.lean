import FengWangKac.PreliminaryMoment

/-!
# Interpolation of the fifth and hundredth moments

For a probability density, Bernoulli's inequality applied to the
bracket power divided by its mean yields Jensen's inequality for
every positive integer exponent.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {f : Velocity → ℝ}

private theorem moment_tangent {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < M) (n : ℕ) :
    y + (n : ℝ) * (x * y / M - y) ≤ x ^ n * y / M ^ n := by
  have hu := one_add_mul_sub_le_pow
    ((by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hx hm.le)) n
  rw [div_pow] at hu
  convert mul_le_mul_of_nonneg_right hu hy using 1 <;> ring

theorem moment_power_le (k n : ℕ) (hn : 0 < n) (hf : PositiveDensity f)
    (hi : Integrable (fun v => bracket v ^ (k*n) * f v)) :
    Integrable (fun v => bracket v ^ k * f v) ∧
      1 ≤ (∫ v, bracket v ^ k * f v) ∧
      (∫ v, bracket v ^ k * f v) ^ n ≤ ∫ v, bracket v ^ (k*n) * f v := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  have hk : Integrable (fun v => bracket v ^ k * f v) := by
    refine hi.mono' ((hc.pow k).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (bracket_pos v).le _) (hf.pos v).le)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (bracket_ge_one v) (Nat.le_mul_of_pos_right _ hn)) (hf.pos v).le
  let M := ∫ v, bracket v ^ k * f v
  have hb : 1 ≤ M := hf.mass.ge.trans
    (integral_mono hf.integrable hk fun v =>
      le_mul_of_one_le_left (hf.pos v).le (one_le_pow₀ (bracket_ge_one v)))
  refine ⟨hk,hb,?_⟩
  have hm := zero_lt_one.trans_le hb
  have ha (v) : f v + (n : ℝ) * (bracket v ^ k * f v / M - f v) ≤
      bracket v ^ (k*n) * f v / M ^ n := by
    rw [pow_mul]
    exact moment_tangent (pow_nonneg (bracket_pos v).le k) (hf.pos v).le hm n
  have ht := integral_mono
    (hf.integrable.add'' (((hk.div_const M).sub' hf.integrable).const_mul (n : ℝ)))
    (hi.div_const (M ^ n)) ha
  rw [integral_add hf.integrable (((hk.div_const M).sub' hf.integrable).const_mul _),
    integral_const_mul,integral_sub (hk.div_const M) hf.integrable,
    integral_div,integral_div,hf.mass] at ht
  change 1 + (n : ℝ) * (M / M - 1) ≤ _ at ht
  rw [div_self hm.ne',sub_self,mul_zero,add_zero,le_div_iff₀ (pow_pos hm n),one_mul] at ht
  exact ht

theorem moment5_of_moment100 (hf : PositiveDensity f)
    (hi : Integrable (fun v => bracket v ^ 100 * f v)) :
    Integrable (fun v => bracket v ^ 5 * f v) ∧
      1 ≤ (∫ v, bracket v ^ 5 * f v) ∧
      (∫ v, bracket v ^ 5 * f v) ^ 20 ≤ ∫ v, bracket v ^ 100 * f v :=
  moment_power_le 5 20 (by decide) hf hi

end FengWangKac
