import FengWangKac.HighEnergy
import FengWangKac.RenyiComparison
import FengWangKac.WeightedCovariance

/-!
# A bounded part of an entropy-controlled density

The energy controls the mass outside the ball of radius four. Inside
the ball we remove the region of high density, using the entropy relative
to the Maxwellian to control its mass. The remaining probability, after
normalization, has a common compactly supported integrable envelope.
-/

noncomputable section
open MeasureTheory Real Set Metric

namespace FengWangKac.EntropyCoercivity
open WeightedCovariance

variable {f : Velocity → ℝ} {H : ℝ}

def level (H : ℝ) := 4 * (1 + |H|)

theorem level_pos (H : ℝ) : 0 < level H := by unfold level; positivity

def threshold (H : ℝ) := exp (level H - log maxwellianScale)

def retained (H : ℝ) (f : Velocity → ℝ) :=
  closedBall (0 : Velocity) 4 ∩ {v | f v ≤ threshold H}

theorem measurable_retained (H : ℝ) (hc : Continuous f) : MeasurableSet (retained H f) :=
  measurableSet_closedBall.inter (measurableSet_le hc.measurable measurable_const)

private theorem nonnegative {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x * log (x / y) + y := by
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', sub_mul (y / x), div_mul_cancel₀ _ hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith only [h,hx]

private theorem pointwise (H : ℝ) (hf : PositiveDensity f) (v : Velocity) :
    f v ≤ (retained H f).indicator f v + (1 / 16) * (‖v‖ ^ 2 * f v) +
      (f v * log (f v / maxwellian v) + maxwellian v) / level H := by
  have hh := level_pos H
  have hp := hf.pos v
  have hv := maxwellian_pos v
  have hr := div_nonneg (nonnegative hp hv) hh.le
  have hi := indicator_nonneg (s := retained H f) (f := f) (fun w _ => (hf.pos w).le) v
  have he : 0 ≤ (1 / 16) * (‖v‖ ^ 2 * f v) := by positivity
  by_cases hb : v ∈ closedBall (0 : Velocity) 4
  · by_cases hl : f v ≤ threshold H
    · rw [indicator_of_mem (show v ∈ retained H f from ⟨hb,hl⟩)]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right he) hr
    · have hg : level H ≤ log (f v / maxwellian v) := by
        have h := log_le_log (exp_pos _) (le_of_not_ge hl)
        rw [log_exp] at h
        rw [log_div hp.ne' hv.ne',log_maxwellian]
        linarith only [h,sq_nonneg ‖v‖]
      refine le_add_of_nonneg_of_le (add_nonneg hi he) ((le_div_iff₀ hh).mpr ?_)
      exact (mul_le_mul_of_nonneg_left hg hp.le).trans (le_add_of_nonneg_right hv.le)
  · rw [mem_closedBall,dist_zero_right,not_le] at hb
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb.le 2) hp.le
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hi (by linarith only [h])) hr

theorem retained_mass (hf : PositiveDensity f) (hc : Continuous f)
    (he : (∫ v, ‖v‖ ^ 2 * f v) = 3)
    (hi : Integrable (fun v => f v * log (f v / maxwellian v)))
    (hh : velocityEntropy f maxwellian ≤ H) :
    1 / 2 ≤ ∫ v, (retained H f).indicator f v := by
  have hM := Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  have hF := hf.integrable
  have h₁ := hF.indicator (measurable_retained H hc)
  have h₂ := (Integrable.of_integral_ne_zero (he.trans_ne (by norm_num))).const_mul (1 / 16 : ℝ)
  have h₃ := (hi.add'' hM).div_const (level H)
  have h := integral_mono hF ((h₁.add'' h₂).add'' h₃) (pointwise H hf)
  rw [hf.mass,integral_add (h₁.add'' h₂) h₃,integral_add h₁ h₂,integral_const_mul,he,
    integral_div,integral_add hi hM,integral_maxwellian] at h
  have hu : (velocityEntropy f maxwellian + 1) / level H ≤ 1 / 4 := by
    rw [div_le_iff₀ (level_pos H),level]
    linarith only [hh,le_abs_self H]
  unfold velocityEntropy at hu
  linarith only [h,hu]

end FengWangKac.EntropyCoercivity
