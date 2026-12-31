import FengWangKac.BoltzmannHSLiExpansion

/-! # Three weighted Hardy squares for the radial Gaussian form -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


def hardyFlux (z : ℝ → ℝ) (r : ℝ) :=
  weight r * (-1 / (2 * r) * deriv z r ^ 2 +
    (3 / (8 * r ^ 3) - 3 / (4 * r)) * z r ^ 2)

/-- The first two squares together attain the critical inverse fourth
power coefficient in angular degree two at the threshold γ = −3. -/
def squares (z : ℝ → ℝ) (r : ℝ) :=
  (deriv (deriv z) r + deriv z r / (2 * r)) ^ 2 +
    3 / (4 * r ^ 2) * (deriv z r - z r / (2 * r)) ^ 2 +
    3 / 2 * (deriv z r + z r / (2 * r)) ^ 2

def remainder (γ m c d : ℝ) (z : ℝ → ℝ) (r : ℝ) :=
  weight r * (squares z r +
    (c - 1 + (3 / 2 + 2 * m - γ ^ 2) / r ^ 2) * deriv z r ^ 2 +
    ((m * (m - 2) - 3 * γ ^ 2 / 4 + 3 / 16) / r ^ 4 +
      (m * (c - 2) - γ ^ 2 / 2 + 3 / 4) / r ^ 2 +
      (γ ^ 2 / 4 + d - 3 / 4)) * z r ^ 2)

def lower (z : ℝ → ℝ) (r : ℝ) :=
  weight r * (2 * deriv z r ^ 2 + 1 / 4 * z r ^ 2)

set_option maxHeartbeats 800000 in
theorem hardy_has (hz : Smooth z) (hr : 0 < r) (γ m c d : ℝ) :
    HasDerivAt (hardyFlux z)
      (expanded γ m c d z r - remainder γ m c d z r) r := by
  have h1 := (hasDerivAt_const r (-1)).fun_div
    ((hasDerivAt_const r 2).fun_mul (hasDerivAt_id' r)) (by positivity)
  have h2 := (hasDerivAt_const r 3).fun_div
    ((hasDerivAt_const r 8).fun_mul ((hasDerivAt_id' r).fun_pow 3)) (by positivity)
  have h3 := (hasDerivAt_const r 3).fun_div
    ((hasDerivAt_const r 4).fun_mul (hasDerivAt_id' r)) (by positivity)
  convert (weight_has hr).fun_mul ((h1.fun_mul ((hz.next.has hr).fun_pow 2)).fun_add
    ((h2.fun_sub h3).fun_mul ((hz.has hr).fun_pow 2))) using 1
  norm_num [expanded, remainder, squares, drift]
  field_simp
  ring

theorem lower_nonneg (z : ℝ → ℝ) (hr : 0 < r) : 0 ≤ lower z r := by
  have := weight_pos hr
  unfold lower
  positivity

theorem lower_le_remainder (hg : γ ^ 2 ∈ Icc (4 : ℝ) 9) (hm : 15 / 4 ≤ m)
    (hc : 3 ≤ c) (hd : 0 ≤ d) (z : ℝ → ℝ) (hr : 0 < r) :
    lower z r ≤ remainder γ m c d z r := by
  have h₁ : 0 ≤ 3 / 2 + 2 * m - γ ^ 2 := by linarith [hg.2]
  have h₂ : 0 ≤ m * (m - 2) - 3 * γ ^ 2 / 4 + 3 / 16 := by
    nlinarith [hg.2, sq_nonneg (m - 15 / 4)]
  have h₃ : 0 ≤ m * (c - 2) - γ ^ 2 / 2 + 3 / 4 := by
    nlinarith [hg.2, mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hc)]
  have h₄ : 1 / 4 ≤ γ ^ 2 / 4 + d - 3 / 4 := by linarith [hg.1]
  have h₅ : 2 ≤ c - 1 + (3 / 2 + 2 * m - γ ^ 2) / r ^ 2 :=
    (show (2 : ℝ) ≤ c - 1 by linarith).trans (le_add_of_nonneg_right (by positivity))
  unfold lower remainder
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (weight_pos hr).le
  · exact (mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)).trans
      (le_add_of_nonneg_left (by unfold squares; positivity))
  · exact mul_le_mul_of_nonneg_right (h₄.trans (le_add_of_nonneg_left (by positivity)))
      (sq_nonneg _)

end Fisher.GaussianMode
end FengWangKac.Boltzmann
