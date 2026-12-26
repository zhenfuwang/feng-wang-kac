import FengWangKac.ShortHeatEnvelope
import FengWangKac.FluxDerivative
import FengWangKac.Conservation

/-!
# A heat-regularized additive test for the particle generator

We compare a difference of two kernels with the sum of two one-center
weights. The comparison holds for all separations, including those much
larger than the heat length. This avoids a second inverse separation in
the bound for the Coulomb drift.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortPair

open ShortHeat

def potential (f : Velocity → ℝ) (s : ℝ) := flow (logDensity f) s

def budget (f : Velocity → ℝ) (s : ℝ) :=
  flow (fun y => ‖logGradient f y‖ ^ 2 / bracket y ^ 4) s

def test (f : Velocity → ℝ) (s : ℝ) {N : ℕ} (V : Configuration N) :=
  ∑ i, potential f s (V i)

/-- A one-center estimate for a difference quotient of the Gaussian. -/
def scale (s : ℝ) (z : Velocity) := 1 / √s + ‖z‖ / (2*s)

variable {s : ℝ}

theorem scale_pos (hs : 0 < s) (z : Velocity) : 0 < scale s z := by
  unfold scale
  positivity

private theorem exp_difference (hs : 0 < s) {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hh : b ≤ a + r) :
    exp (-(a^2)/(4*s)) - exp (-(b^2)/(4*s)) ≤
      r * (1 / √s + a / (2*s)) * exp (-(a^2)/(4*s)) := by
  by_cases h : √s ≤ r
  · have h1 : 1 ≤ r * (1 / √s + a / (2*s)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (by positivity : 0 ≤ a / (2*s))) hr)
      rw [← mul_div_assoc,mul_one]
      exact (one_le_div (sqrt_pos.mpr hs)).mpr h
    exact (sub_le_self _ (exp_pos _).le).trans
      (le_mul_of_one_le_left (exp_pos _).le h1)
  have hs' := sqrt_pos.mpr hs
  have hh' : b^2 ≤ (a+r)^2 := pow_le_pow_left₀ hb hh 2
  have hu : r^2 ≤ 4*r*√s := by nlinarith [not_le.mp h]
  have hv : -(b^2)/(4*s) - (-(a^2)/(4*s)) ≥ -(r * (1 / √s + a / (2*s))) := by
    rw [show 1 / √s = √s / s by
      rw [div_eq_div_iff hs'.ne' hs.ne',one_mul,← sq,sq_sqrt hs.le]]
    field_simp
    linarith
  have hzero := add_one_le_exp (-(b^2)/(4*s) - (-(a^2)/(4*s)))
  rw [exp_sub] at hzero
  have h₁ := (le_div_iff₀ (exp_pos _)).mp hzero
  linarith only [h₁,mul_le_mul_of_nonneg_right hv (exp_pos (-(a^2)/(4*s))).le]


theorem kernel_difference (hs : 0 < s) (x z y : Velocity) :
    |kernel s (x-y) - kernel s (z-y)| ≤ ‖x-z‖ *
      (scale s (x-y) * kernel s (x-y) + scale s (z-y) * kernel s (z-y)) := by
  have h (x z : Velocity) : kernel s (x-y) - kernel s (z-y) ≤
      ‖x-z‖ * (scale s (x-y) * kernel s (x-y)) := by
    have hb : ‖z-y‖ ≤ ‖x-y‖ + ‖x-z‖ := by
      rw [norm_sub_rev x z,add_comm]
      exact norm_sub_le_norm_sub_add_norm_sub z x y
    unfold kernel scale
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left (exp_difference hs (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hb) (gain_pos hs).le).trans_eq ?_
    unfold gain
    ring
  rw [abs_le, mul_add]
  refine ⟨neg_le.mpr ?_,(h x z).trans (le_add_of_nonneg_right
    (mul_nonneg (norm_nonneg _) (mul_nonneg (scale_pos hs _).le (kernel_pos hs _).le)))⟩
  rw [neg_sub]
  have hz := h z x
  rw [norm_sub_rev z x] at hz
  exact hz.trans (le_add_of_nonneg_left
    (mul_nonneg (norm_nonneg _) (mul_nonneg (scale_pos hs _).le (kernel_pos hs _).le)))

end FengWangKac.ShortPair
