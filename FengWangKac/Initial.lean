import FengWangKac.HighEnergy
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Assumption 1.2 and the initial lower bound of Section 2.1

The mass, second moment and logarithmic gradient suffice for the lower
bound. Comparison with a unit Gaussian avoids any choice of a point where
the density attains a lower bound. The constants are independent of the
value of the density at the origin.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- The five numerical data in the statements of the two main theorems. -/
structure InitialBounds where
  H₀ : ℝ
  I₀ : ℝ
  L₀ : ℝ
  L₁ : ℝ
  L₂ : ℝ
  gaussian_pos : 0 < L₀
  gradient_pos : 0 < L₁
  hessian_pos : 0 < L₂

def logDensity (f : Velocity → ℝ) := fun v => log (f v)

def logGradient (f : Velocity → ℝ) := gradient (logDensity f)

def logHessian (f : Velocity → ℝ) := fderiv ℝ (logGradient f)

/-- Classical interpretation of Assumption 1.2. The Hessian bound uses
the operator norm. Integrability is explicit for quantities that can vanish. -/
structure InitialDensity (b : InitialBounds) (f : Velocity → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ v, 0 ≤ f v
  mass : (∫ v, f v) = 1
  momentum_int : Integrable (fun v => f v • v)
  momentum : (∫ v, f v • v) = 0
  energy : (∫ v, ‖v‖ ^ 2 * f v) = 3
  entropy_int : Integrable (fun v => f v * log (f v))
  entropy : (∫ v, f v * log (f v)) = b.H₀
  fisher_int : Integrable (fun v => ‖logGradient f v‖ ^ 2 * f v)
  fisher : (∫ v, ‖logGradient f v‖ ^ 2 * f v) = b.I₀
  gaussian : ∀ v, f v ≤ b.L₀ * exp (-‖v‖ ^ 2 / b.L₀)
  log_diff : Differentiable ℝ (logDensity f)
  gradient_diff : Differentiable ℝ (logGradient f)
  gradient_bound : ∀ v, ‖logGradient f v‖ ≤ b.L₁ * bracket v
  hessian_bound : ∀ v, ‖logHessian f v‖ ≤ b.L₂ * bracket v ^ 2

variable {b : InitialBounds} {f : Velocity → ℝ}

/-- In Lean, log is total at zero. Continuity of both f and its logarithm
still forces positivity on the connected velocity space for unit mass. -/
theorem InitialDensity.pos (h : InitialDensity b f) (v : Velocity) : 0 < f v := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! hzero
    have hm := h.mass
    simp [hzero] at hm
  let g := fun x => f x / exp (logDensity f x)
  have hg : Continuous g :=
    h.continuous.div (Real.continuous_exp.comp h.log_diff.continuous) (fun x => (exp_pos _).ne')
  have hone (x : Velocity) (hx : f x ≠ 0) : g x = 1 := by
    unfold g logDensity
    rw [exp_log (lt_of_le_of_ne (h.nonneg x) (Ne.symm hx)), div_self hx]
  by_contra! hv
  have hz := le_antisymm hv (h.nonneg v)
  have hv' : g v = 0 := by simp [g, hz]
  obtain ⟨x, hx⟩ := intermediate_value_univ v w hg
    (show (1 / 2 : ℝ) ∈ Icc (g v) (g w) by rw [hv', hone w hw]; constructor <;> norm_num)
  by_cases hx' : f x = 0
  · norm_num [g, hx'] at hx
  · rw [hone x hx'] at hx
    norm_num at hx

theorem InitialDensity.integrable (h : InitialDensity b f) : Integrable f :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem InitialDensity.bounded (h : InitialDensity b f) (v : Velocity) : ‖f v‖ ≤ b.L₀ := by
  rw [Real.norm_of_nonneg (h.nonneg _)]
  exact (h.gaussian v).trans (mul_le_of_le_one_right b.gaussian_pos.le
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      b.gaussian_pos.le)))

/-- Integrate the logarithmic gradient on a ball containing the segment. -/
theorem logDensity_sub_le {L : ℝ} (hL : 0 ≤ L) (hd : Differentiable ℝ (logDensity f))
    (hg : ∀ v, ‖logGradient f v‖ ≤ L * bracket v) (v w : Velocity) :
    log (f w) - log (f v) ≤ 2 * L * (1 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  let R := max ‖v‖ ‖w‖
  let B := √(1 + R ^ 2)
  have hb (x : Velocity) (hx : x ∈ Metric.closedBall (0 : Velocity) R) :
      ‖fderiv ℝ (logDensity f) x‖ ≤ L * B := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx' : bracket x ≤ B := sqrt_le_sqrt
      (add_le_add_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) _)
    have heq : ‖logGradient f x‖ = ‖fderiv ℝ (logDensity f) x‖ := by
      simp [logGradient, gradient]
    rw [← heq]
    exact (hg x).trans (mul_le_mul_of_nonneg_left hx' hL)
  have hmean := (convex_closedBall (0 : Velocity) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) hb (x := v) (y := w)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _)
  have hR : R ≤ B := (Real.le_sqrt (le_trans (norm_nonneg v) (le_max_left _ _))
    (by positivity)).mpr (by linarith)
  have hdist : ‖w - v‖ ≤ 2 * B := (norm_sub_le _ _).trans (by
    rw [two_mul]; exact add_le_add ((le_max_right _ _).trans hR) ((le_max_left _ _).trans hR))
  have hsq : B ^ 2 ≤ 1 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    unfold B R
    rw [Real.sq_sqrt (by positivity)]
    rcases max_choice ‖v‖ ‖w‖ with h | h <;> rw [h] <;> nlinarith
  calc
    _ ≤ ‖logDensity f w - logDensity f v‖ := le_abs_self _
    _ ≤ L * B * ‖w - v‖ := hmean
    _ ≤ L * B * (2 * B) := mul_le_mul_of_nonneg_left hdist (by unfold B; positivity)
    _ = 2 * L * B ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- A Gaussian minorant depending only on the gradient constant, with
the mass and second moment normalized as in Assumption 1.2. -/
theorem gaussian_lower_of_log_gradient {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ v, 0 < f v) (hm : (∫ v, f v) = 1) (he : (∫ v, ‖v‖ ^ 2 * f v) = 3)
    (hd : Differentiable ℝ (logDensity f)) (hg : ∀ v, ‖logGradient f v‖ ≤ L * bracket v)
    (v : Velocity) :
    exp (-log maxwellianScale - 3 / 2 - 8 * L) * exp (-(2 * L) * ‖v‖ ^ 2) ≤ f v := by
  let a := 1 - log maxwellianScale - log (f v) - 2 * L * (1 + ‖v‖ ^ 2)
  let d := 2 * L + 1 / 2
  have hpt (w : Velocity) : a * f w - d * (‖w‖ ^ 2 * f w) ≤ maxwellian w := by
    have hratio := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (div_pos (maxwellian_pos w) (hp w))) (hp w).le
    rw [log_div (maxwellian_pos w).ne' (hp w).ne', log_maxwellian,
      sub_mul (maxwellian w / f w), div_mul_cancel₀ _ (hp w).ne'] at hratio
    have hdiff := mul_le_mul_of_nonneg_right (logDensity_sub_le hL hd hg v w) (hp w).le
    unfold a d
    linarith only [hratio, hdiff]
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hj := Integrable.of_integral_ne_zero (he.trans_ne (by norm_num))
  have hk := Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  have h := integral_mono ((hi.const_mul a).sub (hj.const_mul d)) hk hpt
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi.const_mul a) (hj.const_mul d), integral_const_mul, integral_const_mul,
    hm, he, integral_maxwellian] at h
  rw [← exp_add, ← Real.le_log_iff_exp_le (hp v)]
  unfold a d at h
  linarith

theorem InitialDensity.gaussian_lower (h : InitialDensity b f) (v : Velocity) :
    exp (-log maxwellianScale - 3 / 2 - 8 * b.L₁) * exp (-(2 * b.L₁) * ‖v‖ ^ 2) ≤ f v :=
  gaussian_lower_of_log_gradient b.gradient_pos.le h.pos h.mass h.energy h.log_diff h.gradient_bound v

end FengWangKac
