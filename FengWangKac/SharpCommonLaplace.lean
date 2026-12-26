import FengWangKac.SharpCommonScore

/-! # Exponential tilt of the smoothed score -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open HigherBernstein

variable {l L G H c : ℝ}

def scoreCost (l L G : ℝ) := (2*G)^2 * momentBound l L (2+2*G) 1

theorem scoreCost_nonneg (hL : 0 < L) (l G : ℝ) : 0 ≤ scoreCost l L G :=
  mul_nonneg (sq_nonneg _) (momentBound_nonneg hL _ _ _)

theorem tilt_point (d : Datum G H) (i : Fin 3) (hc : |c| ≤ d.h) (v : Velocity) :
    let x := c * partialD [i] (logDensity d.ref) v
    exp x ≤ 1 + x + (d.h^2 * (2*G)^2) * exp ((2 + 2*G) * bracket v) := by
  intro x
  have hh := d.small
  have hg := d.flux.gradient_nonneg
  have hb := bracket_pos v
  have hu : |x| ≤ d.h * (2*G * bracket v) := by
    unfold x
    rw [abs_mul]
    exact mul_le_mul hc (d.score_le i v) (abs_nonneg _) hh.le
  have hv := hu.trans (mul_le_of_le_one_left (by positivity) d.large)
  have hw : bracket v ^ 2 ≤ exp (2 * bracket v) := by
    rw [two_mul,Real.exp_add,sq]
    have he : bracket v ≤ exp (bracket v) := by linarith only [add_one_le_exp (bracket v)]
    exact mul_self_le_mul_self hb.le he
  have ha := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow d.h,mul_pow (2*G)] at ha
  refine (exp_error x).trans (add_le_add le_rfl ?_)
  rw [add_mul,Real.exp_add]
  refine (mul_le_mul ha (Real.exp_le_exp.mpr hv) (exp_pos _).le (by positivity)).trans ?_
  rw [← mul_assoc (d.h^2),← mul_assoc _ _ (exp (2*G * bracket v))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (exp_pos _).le

theorem tilt (hl : 0 < l) (hL : 0 < L) (d : Datum G H)
    (hf : GaussianProfile l L d.ref) (i : Fin 3) (hc : |c| ≤ d.h) :
    Integrable (fun v => exp (c * partialD [i] (logDensity d.ref) v) * d.ref v) ∧
    (∫ v, exp (c * partialD [i] (logDensity d.ref) v) * d.ref v) ≤
      exp (d.h^2 * scoreCost l L G) := by
  let X := fun v => partialD [i] (logDensity d.ref) v
  let B := d.h^2 * (2*G)^2
  have hs : ContDiff ℝ ∞ (logDensity d.ref) := d.smooth.log (fun v => (d.positive v).ne')
  have hX : Continuous X := (HigherBernstein.smooth hs _).continuous
  have hi := score_integrable hl hL d hf i
  have he := score_mean hf.toPositiveDensity d.smooth i hi
  obtain ⟨hw,hw'⟩ := exp_integrable hl hL hf (2+2*G)
  let Y := fun v => d.ref v + c * (X v * d.ref v) + B * (exp ((2+2*G) * bracket v) * d.ref v)
  have hY : Integrable Y := (hf.integrable.add (hi.const_mul c)).add (hw.const_mul B)
  have hu (v : Velocity) : exp (c * X v) * d.ref v ≤ Y v := by
    exact (mul_le_mul_of_nonneg_right (tilt_point d i hc v) (d.positive v).le).trans_eq
      (by unfold Y B X; ring)
  have hv : Integrable (fun v => exp (c * X v) * d.ref v) := by
    refine hY.mono' (((continuous_const.mul hX).rexp.mul d.smooth.continuous).aestronglyMeasurable)
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (d.positive v).le)]
    exact hu v
  refine ⟨hv,(integral_mono hv hY hu).trans (le_trans ?_ (add_one_le_exp _))⟩
  change (∫ v, d.ref v + c * (partialD [i] (logDensity d.ref) v * d.ref v) +
    B * (exp ((2+2*G) * bracket v) * d.ref v)) ≤ _
  have hsum : Integrable (fun v => d.ref v + c * (partialD [i] (logDensity d.ref) v * d.ref v)) :=
    hf.integrable.add (hi.const_mul c)
  rw [integral_add hsum (hw.const_mul B),
    integral_add hf.integrable (hi.const_mul c),integral_const_mul,integral_const_mul,
    he,hf.mass,mul_zero,add_zero]
  unfold scoreCost B
  rw [add_comm _ (1:ℝ),← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw' (by positivity))

end FengWangKac.Sharp.Common
