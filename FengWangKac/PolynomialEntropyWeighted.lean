import FengWangKac.TruncatedGroundState

/-!
# Entropy for densities below a polynomial envelope

The logarithm of a polynomial grows at most quadratically. This gives
a time-independent bound for the entropy by the weighted deviation of
the square root of the density ratio, without a global density ceiling.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.PolynomialEntropy
open GroundState TruncatedGroundState

variable {P : ℝ} {f : Velocity → ℝ}

def coefficient (P : ℝ) := P + 7 + |log maxwellianScale|

theorem coefficient_pos (hp : 0 < P) : 0 < coefficient P := by
  unfold coefficient
  positivity

theorem log_bound (hp : 0 < P) (h : PositiveDensity f)
    (hu : ∀ v, f v ≤ P * bracket v ^ 6) (v : Velocity) :
    log (f v / maxwellian v) ≤ coefficient P * bracket v ^ 2 := by
  have hv := bracket_pos v
  have ha := log_le_log (h.pos v) (hu v)
  rw [log_mul hp.ne' (by positivity),log_pow,Nat.cast_ofNat] at ha
  have hb : log (bracket v) ≤ bracket v ^ 2 :=
    (log_le_sub_one_of_pos hv).trans ((sub_le_self _ zero_le_one).trans
      (le_self_pow₀ (bracket_ge_one v) (by decide)))
  have hc := mul_nonneg (show 0 ≤ P + |log maxwellianScale| by positivity) (sq_nonneg ‖v‖)
  rw [log_div (h.pos v).ne' (maxwellian_pos v).ne',log_maxwellian,coefficient]
  rw [bracket_sq] at hb ⊢
  linarith only [ha,hb,hc,log_le_sub_one_of_pos hp,le_abs_self (log maxwellianScale),
    sq_nonneg ‖v‖]

/-- Close to equilibrium the bound is quadratic in the deviation.
Above twice the equilibrium amplitude, the logarithmic bound suffices. -/
private theorem compare {z B : ℝ} (hz : 0 < z) (hB : 0 ≤ B) (hl : log (z ^ 2) ≤ B) :
    z ^ 2 * log (z ^ 2) - z ^ 2 + 1 ≤ (5 + 4 * B) * (z - 1) ^ 2 := by
  rcases le_total z 2 with h|h
  · have ht : log (z ^ 2) ≤ 2 * (z - 1) := by
      rw [log_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz) zero_le_two
    have he := mul_le_mul_of_nonneg_left ht (sq_nonneg z)
    have hs := mul_le_mul_of_nonneg_right
      (show 2 * z + 1 ≤ 5 + 4 * B by linarith only [h,hB]) (sq_nonneg (z-1))
    linarith only [he,hs]
  · have hs : z ^ 2 ≤ 4 * (z-1) ^ 2 := by nlinarith only [h]
    have hx : 1 ≤ z ^ 2 := one_le_pow₀ (by linarith only [h])
    linarith only [hx,mul_le_mul_of_nonneg_right hs hB,sq_nonneg (z-1),
      mul_le_mul_of_nonneg_left hl (sq_nonneg z)]

def cost (P : ℝ) := 5 + 4 * coefficient P

theorem cost_pos (hp : 0 < P) : 0 < cost P := by
  have := coefficient_pos hp
  unfold cost
  positivity

theorem pointwise (hp : 0 < P) (h : PositiveDensity f)
    (hu : ∀ v, f v ≤ P * bracket v ^ 6) (v : Velocity) :
    f v * log (f v / maxwellian v) - f v + maxwellian v ≤
      cost P * (bracket v ^ 2 * deviation (groundState f) v) := by
  have hs : groundState f v ^ 2 = f v / maxwellian v :=
    Real.sq_sqrt (div_pos (h.pos v) (maxwellian_pos v)).le
  have hi := compare (pos h.pos v) (mul_nonneg (coefficient_pos hp).le (sq_nonneg (bracket v)))
    (by rw [hs]; exact log_bound hp h hu v)
  have hv := one_le_pow₀ (bracket_ge_one v) (n := 2)
  have hx : 5 + 4 * (coefficient P * bracket v ^ 2) ≤ cost P * bracket v ^ 2 := by
    unfold cost
    linarith only [hv]
  have hh := mul_le_mul_of_nonneg_right
    (hi.trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))) (maxwellian_pos v).le
  rw [add_mul,sub_mul,one_mul,mul_right_comm (groundState f v ^ 2),square h.pos,hs] at hh
  exact hh.trans_eq (by unfold deviation; ring)

theorem entropy_weighted (hp : 0 < P) (h : PositiveDensity f)
    (hc : ContDiff ℝ 1 f) (hu : ∀ v, f v ≤ P * bracket v ^ 6)
    (he : Integrable (fun v => f v * log (f v / maxwellian v)))
    (hi : Integrable (fun v => bracket v ^ 2 * f v)) :
    velocityEntropy f maxwellian ≤ cost P *
      ∫ v, bracket v ^ 2 * deviation (groundState f) v := by
  have hw := (TruncatedGroundState.weighted_integrable hi (smooth hc h.pos).continuous
    (fun v => (pos h.pos v).le) (fun v => (square h.pos v).le)).const_mul (cost P)
  have hl := integral_mono ((he.sub' h.integrable).add'' maxwellian_integrable) hw
    (pointwise hp h hu)
  rw [integral_add (he.sub' h.integrable) maxwellian_integrable,integral_sub he h.integrable,
    integral_const_mul,h.mass,integral_maxwellian,sub_add_cancel] at hl
  exact hl

end FengWangKac.PolynomialEntropy
