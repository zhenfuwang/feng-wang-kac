import FengWangKac.SharpCommonLogGrowth

/-!
# Centering and the one-particle Laplace estimate

The score is centered by integration by parts. Its linear pointwise
bound gives an exponential moment. The quadratic error in the Laplace
transform is uniform in the smoothed reference.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein

variable {l L G H h : ℝ} {f : Velocity → ℝ}

theorem exp_error (x : ℝ) : exp x ≤ 1 + x + x^2 * exp |x| := by
  have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hu
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith only [hu,mul_le_mul_of_nonneg_left hu hx]
  have hw := mul_le_mul_of_nonpos_left (add_one_le_exp x) hx
  have he := le_mul_of_one_le_right (sq_nonneg x) (one_le_exp (abs_nonneg x))
  linarith only [hu,hw,he]

theorem exp_integrable (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f) (B : ℝ) :
    Integrable (fun v => exp (B * bracket v) * f v) ∧
    (∫ v, exp (B * bracket v) * f v) ≤ momentBound l L B 1 := by
  have he := exp_moment (g := fun v => exp (B * bracket v)) hl hL zero_le_one zero_lt_one
    hf (by unfold bracket; fun_prop) (B := B) (fun v => by rw [one_mul,abs_of_pos (exp_pos _)])
  simpa only [Real.rpow_one,abs_of_pos (exp_pos _),one_mul] using he

theorem score_mean {f : Velocity → ℝ} (hf : PositiveDensity f)
    (hd : ContDiff ℝ ∞ f) (i : Fin 3)
    (hi : Integrable (fun v => partialD [i] (logDensity f) v * f v)) :
    (∫ v, partialD [i] (logDensity f) v * f v) = 0 := by
  have hs : ContDiff ℝ ∞ (logDensity f) := hd.log (fun v => (hf.pos v).ne')
  have he : (fun v => partialD [i] (logDensity f) v * f v) =
      fun v => fderiv ℝ f v (basis i) := by
    funext v
    rw [mul_comm,← congrFun (Ordered.density_first hf.pos (hs.differentiable (by simp)) i) v]
    rfl
  rw [he] at hi ⊢
  simpa using (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1:ℝ)) (g := f) (v := basis i)
    (by simp) (by simpa using hi) (by simpa using hf.integrable)
    (differentiable_const _) (hd.differentiable (by simp)))

theorem score_integrable (hl : 0 < l) (hL : 0 < L) (d : Datum G H)
    (hf : GaussianProfile l L d.ref) (i : Fin 3) :
    Integrable (fun v => partialD [i] (logDensity d.ref) v * d.ref v) := by
  have hs : ContDiff ℝ ∞ (logDensity d.ref) := d.smooth.log fun v => (d.positive v).ne'
  have hm := (HigherBernstein.smooth hs [i]).continuous
  have hi := (exp_integrable hl hL hf 1).1.const_mul (2*G)
  refine hi.mono' (hm.mul d.smooth.continuous).aestronglyMeasurable ?_
  filter_upwards with v
  have hg := d.flux.gradient_nonneg
  have hx : bracket v ≤ exp (1 * bracket v) := by rw [one_mul]; linarith only [add_one_le_exp (bracket v)]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (d.positive v),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((d.score_le i v).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))) (d.positive v).le

end FengWangKac.Sharp.Common
