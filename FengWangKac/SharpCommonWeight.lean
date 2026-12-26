import FengWangKac.SharpCommonMoment
import FengWangKac.SharpCommonGaussian
import FengWangKac.SharpCommonLogGrowth

/-! # Exponential envelopes tested against the sum density -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open HigherBernstein

variable {s u : Velocity → ℝ} {c M r A : ℝ}

structure Tail (s : Velocity → ℝ) (c M : ℝ) : Prop where
  int : Integrable (fun v => s v * exp (c * ‖v‖^2))
  bound : (∫ v, s v * exp (c * ‖v‖^2)) ≤ M

theorem Tail.test (h : Tail s c M) (hc : 0 < c) (hm : Measurable s) (hs : ∀ v, 0 ≤ s v)
    (hr : 0 < r) (hu : Measurable u) (hb : ∀ v, |u v| ≤ exp (A * bracket v)) :
    Moment s u r (exp (c + (r*A)^2 / (4*c)) * M) := by
  let B := exp (c + (r*A)^2 / (4*c))
  refine moment_of_le hu hm hs (h.int.const_mul B) ?_ (fun v => ?_)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.bound (exp_pos _).le
  have he := linear_gaussian (show (0:ℝ) < 2*c by positivity) (r*A) v
  have hd : A * bracket v * r ≤ c + (r*A)^2/(4*c) + c*‖v‖^2 := by
    rw [show 2 * (2*c) = 4*c by ring] at he
    linarith only [he]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hb v) hr.le)
    (hs v)).trans ?_
  unfold B
  rw [← Real.exp_mul,mul_comm (s v),← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hd) (hs v)

theorem Tail.reference (hc : 0 < c) (hM : 0 < M)
    (G H : ℝ) (I : Word) (hi : 0 < I.length) (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ d : Datum G H, ∀ s, Tail s c M → Measurable s → (∀ v, 0 ≤ s v) →
      Moment s (fun v => d.h^I.length * partialD I (logDensity d.ref) v) r C := by
  obtain ⟨A,_,ha⟩ := Datum.log_growth G H I hi
  refine ⟨exp (c + (r*A)^2 / (4*c)) * M,by positivity,?_⟩
  intro d s hs hm hp
  have hd : ContDiff ℝ ∞ (logDensity d.ref) := d.smooth.log fun v => (d.positive v).ne'
  refine hs.test hc hm hp (zero_lt_one.trans hr)
    (measurable_const.mul (HigherBernstein.smooth hd I).continuous.measurable) ?_
  intro v
  rw [abs_mul,abs_of_nonneg (pow_nonneg d.small.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one d.small.le d.large
    (Nat.sub_le I.length 2)) (abs_nonneg _)).trans (ha d v)

end FengWangKac.Sharp.Common
