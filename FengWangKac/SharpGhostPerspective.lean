import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A perspective inequality from tests against bounded weights

Localize the dual weight to its bounded sublevel sets. This avoids
assuming finiteness of the perspective integral in advance.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}

open Filter

variable {q x s : ℝ}

theorem perspective_scale (hx : 0 ≤ x) (hs : 0 ≤ s) (hq : 1 < q) :
    x^q / s^(q-1) = 2^q * ((x/(2*s))^q * s) := by
  rw [rpow_sub_one' hs (by linarith),div_rpow hx (by positivity),
    mul_rpow (by norm_num) hs]
  have h : (2:ℝ)^q ≠ 0 := by positivity
  rw [← mul_assoc,← mul_div_assoc, mul_div_mul_left _ _ h,div_div_eq_mul_div,mul_div_right_comm]

theorem perspective_le (hx : 0 ≤ x) (hs : 0 ≤ s) (hq : 1 < q) :
    2 * ((x/(2*s))^q * s) ≤ ((x/(2*s))^q)^(1-q⁻¹) * x := by
  rcases hs.eq_or_lt with he|hs
  · rw [← he,mul_zero,mul_zero]
    exact mul_nonneg (rpow_nonneg (rpow_nonneg (by simp) _) _) hx
  let u := x/(2*s)
  have hu : 0 ≤ u := by unfold u; positivity
  have hh : (u^q)^(1-q⁻¹) * u = u^q := by
    rw [← Real.rpow_mul hu,← Real.rpow_add_one' hu (by
      rw [mul_sub,mul_one,mul_inv_cancel₀ (by linarith : q ≠ 0)]
      linarith)]
    congr 1
    rw [mul_sub,mul_one,mul_inv_cancel₀ (by linarith : q ≠ 0)]
    ring
  apply le_of_eq
  calc
    _ = (u^q)^(1-q⁻¹) * u * (2*s) := by rw [hh]; unfold u; ring
    _ = (u^q)^(1-q⁻¹) * x := by rw [mul_assoc,show u*(2*s) = x from div_mul_cancel₀ x (by positivity)]

end FengWangKac.Sharp.Ghost
