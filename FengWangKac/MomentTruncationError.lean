import FengWangKac.MomentGrowthTime

/-!
# Quantitative control of both truncation errors

On a fixed time interval the Gaussian envelope bounds the error
in the moment by one higher moment times the cutoff scale. The
generator error uses only the moment of the original order.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.MomentGrowth

open WeakTimeMass

variable {g : ℝ → Velocity → ℝ} {f : Velocity → ℝ} {K A α t r M : ℝ} {n : ℕ}

theorem moment_cutoff_error (hc : Continuous (g t)) (hn : ∀ v, 0 ≤ g t v)
    (hα : 0 < α) (hu : ∀ v, g t v ≤ A * exp (-α * ‖v‖ ^ 2)) (hr : 0 < r) :
    truncated n g t 0 ≤ truncated n g t r +
      (∫ v : Velocity, bracket v ^ (n+5) * (A * exp (-α * ‖v‖ ^ 2))) * r := by
  have hi := integrable_of_upper (n+4) hc hn hα hu
  have hj := (gaussian_power (n+5) A hα).mul_const r
  have ht : Integrable (fun v => approx n r v * g t v) :=
    ((approx_smooth n r).continuous.mul hc).integrable_of_hasCompactSupport
      (approx_compact n hr).mul_right
  rw [truncated_zero, truncated, ← integral_mul_const, ← integral_add ht hj]
  refine integral_mono hi (ht.add'' hj) fun v => ?_
  have hp := bracket_pos v
  have he := (abs_le.mp (cutoff_diff hr v)).1
  have h₁ := mul_le_mul_of_nonneg_right he (mul_nonneg (pow_pos hp (n+4)).le (hn v))
  have h₂ := mul_le_mul_of_nonneg_left (hu v) (show 0 ≤ bracket v ^ (n+5) * r by positivity)
  rw [pow_succ _ (n+4)] at h₂
  rw [approx,power,pow_succ _ (n+4)]
  linarith only [h₁,h₂]

theorem production_error (h : Data n K f) (hα : 0 < α)
    (hu : ∀ v, f v ≤ A * exp (-α * ‖v‖ ^ 2)) (hr : 0 < r) (hM : 0 ≤ M)
    (S : Velocity → DiffusionFrame) (hS : ∀ v p, frameQuadratic (S v) p = landauQuadratic f v p)
    (he : ∀ v, |action f (approx n r) S v - action f (power (n+4)) S v| ≤
      M * r * bracket v ^ (n+4)) {Y : ℝ} (hy : 0 ≤ Y)
    (hb : (∫ v, f v * action f (power (n+4)) S v) ≤ Y) :
    (∫ v, f v * action f (approx n r) S v) ≤
      Y + M * r * ∫ v : Velocity, bracket v ^ (n+4) * (A * exp (-α * ‖v‖ ^ 2)) := by
  have hi := (h.action_bound hS).1
  let G := fun v : Velocity => bracket v ^ (n+4) * (A * exp (-α * ‖v‖ ^ 2))
  have hg : Integrable G := gaussian_power _ A hα
  by_cases hj : Integrable (fun v => f v * action f (approx n r) S v)
  · have hh : ‖∫ v, f v * action f (approx n r) S v - f v * action f (power (n+4)) S v‖ ≤
        M * r * ∫ v, G v := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hg.const_mul _) (ae_of_all _ fun v => ?_)
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (h.nonneg v),Real.norm_eq_abs]
      refine (mul_le_mul (hu v) (he v) (abs_nonneg _) ((h.nonneg v).trans (hu v))).trans_eq ?_
      unfold G
      ring
    rw [integral_sub hj hi,Real.norm_eq_abs] at hh
    change _ ≤ Y + M * r * ∫ v, G v
    linarith only [hb,(abs_le.mp hh).2]
  · rw [integral_undef hj]
    exact add_nonneg hy (mul_nonneg (by positivity) (integral_nonneg fun v =>
      mul_nonneg (pow_pos (bracket_pos v) _).le ((h.nonneg v).trans (hu v))))

end FengWangKac.MomentGrowth
