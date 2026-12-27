import FengWangKac.BoltzmannEntropyCost
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Entropy and fractional powers of the square-root gap -/

noncomputable section
open Real Set

namespace FengWangKac.Boltzmann

variable {x y u v p s : ℝ}

def rootGap (x y : ℝ) := (√x - √y)^2

theorem gap_nonneg (x y : ℝ) : 0 ≤ rootGap x y := sq_nonneg _

theorem gap_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : y = 0 → x = 0) :
    rootGap x y ≤ ell x y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,rootGap,ell,sq_sqrt hy]
  have hp := hy.lt_of_ne (fun e => h.ne' (hz e.symm))
  have he := ell_nonneg h.le (mul_pos (sqrt_pos.mpr h) (sqrt_pos.mpr hp))
  rw [ell,log_div h.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_sqrt h.le,log_sqrt hp.le] at he
  rw [rootGap,ell,log_div h.ne' hp.ne',sub_sq,sq_sqrt h.le,sq_sqrt hp.le]
  linarith only [he]

theorem power_sqrt (hx : 0 ≤ x) (s : ℝ) : (√x) ^ (2*s) = x ^ s := by
  rw [sqrt_eq_rpow,← rpow_mul hx,show 1/2*(2*s) = s by ring]

theorem power_gap (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hs' : 2*s ≤ 1) :
    x ^ s ≤ y ^ s + rootGap x y ^ s := by
  rw [← power_sqrt hx,← power_sqrt hy]
  have h : √x ≤ √y + |√x - √y| := by linarith only [le_abs_self (√x - √y)]
  refine (rpow_le_rpow (sqrt_nonneg _) h (by positivity : 0 ≤ 2*s)).trans ?_
  refine (rpow_add_le_add_rpow (sqrt_nonneg _) (abs_nonneg _) (by positivity) hs').trans_eq ?_
  rw [← power_sqrt (gap_nonneg x y) s,rootGap,sqrt_sq_eq_abs]

theorem weighted_power (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    x ^ s ≤ s*x + (1-s) := by
  simpa using Real.geom_mean_le_arith_mean2_weighted hs (sub_nonneg.mpr hs') hx
    (show (0:ℝ) ≤ 1 by norm_num) (by ring)

theorem product_power (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hs' : 2*s ≤ 1) :
    (x*y) ^ s ≤ s*(x+y) + (1-2*s) := by
  have hh : 2 * √(x*y) ≤ x+y := by
    rw [Real.sqrt_mul hx]
    nlinarith only [sq_sqrt hx,sq_sqrt hy,sq_nonneg (√x - √y)]
  rw [← power_sqrt (mul_nonneg hx hy)]
  refine (weighted_power (sqrt_nonneg _) (by positivity) hs').trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh hs]

theorem fractional_gain (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hs : 0 < s)
    (hs' : 2*s ≤ 1) :
    s⁻¹ * u ^ s - x - y - (s⁻¹-2) ≤ s⁻¹ * rootGap u (x*y) ^ s := by
  have hh := (power_gap hu (mul_nonneg hx hy) hs.le hs').trans
    (add_le_add (product_power hx hy hs.le hs') le_rfl)
  have he := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs.le)
  rw [mul_add s⁻¹,mul_add s⁻¹,inv_mul_cancel_left₀ hs.ne',
    mul_sub s⁻¹,mul_one,mul_comm 2 s,inv_mul_cancel_left₀ hs.ne'] at he
  linarith only [he]

end FengWangKac.Boltzmann
