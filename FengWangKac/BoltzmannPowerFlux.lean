import FengWangKac.BoltzmannRootGap

/-! # A pointwise upper bound with an explicit reversal difference -/

noncomputable section
open Real Set

namespace FengWangKac.Boltzmann

variable {x y u v p s : ℝ}

def powerTest (s x : ℝ) := s⁻¹ * x ^ s - (s⁻¹ - 2)

def localCost (s x y u : ℝ) :=
  (s⁻¹ - 1) * ell u 1 + |x*y - u| + |x-1| * |y-1|

theorem log_power_young (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u → 0 < v) (hs : 0 < s) :
    u * log (v/u) ≤ (s⁻¹ - 1) * ell u 1 - u - 1 + powerTest s v := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,zero_mul,ell,zero_mul,powerTest]
    linarith only [mul_nonneg (inv_nonneg.mpr hs.le) (Real.rpow_nonneg hv s)]
  have h' := hp h
  have he := ell_young h.le zero_lt_one (log (v^s))
  rw [exp_log (by positivity),log_rpow h',one_mul] at he
  have hh := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hs.le)
  rw [mul_sub s⁻¹,mul_left_comm u s,inv_mul_cancel_left₀ hs.ne'] at hh
  rw [log_div h'.ne' h.ne',powerTest]
  simp only [ell,div_one] at hh ⊢
  linarith only [hh]

theorem cost_step (x y u s : ℝ) :
    (s⁻¹ - 1) * ell u 1 - u - 1 + (x+y) ≤ localCost s x y u := by
  rw [localCost,← abs_mul]
  linarith only [le_abs_self (x*y-u),neg_le_abs ((x-1)*(y-1))]

theorem power_flux {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u → 0 < v)
    (hs : 0 < s) (hs' : 2*s ≤ 1) :
    X*u * log (v/u) - (x+y)*(Y-X) ≤
      X * localCost s x y u + s⁻¹ * (Y * rootGap u (x*y) ^ s) +
      (X * powerTest s v - Y * powerTest s u) := by
  have h₁ := mul_le_mul_of_nonneg_left (log_power_young hu hv hp hs) hX
  have h₂ := mul_le_mul_of_nonneg_left (cost_step x y u s) hX
  have h₃ := mul_le_mul_of_nonneg_left (fractional_gain hx hy hu hs hs') hY
  unfold powerTest at h₁ ⊢
  linarith only [h₁,h₂,h₃]

end FengWangKac.Boltzmann
