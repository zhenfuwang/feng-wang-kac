import FengWangKac.BoltzmannHSLiGreen

/-! # Expansion of the symmetric square minus skew square -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


def correction (γ m r : ℝ) :=
  -(2 * m + γ ^ 2 / 2) / r ^ 3 + γ ^ 2 / (2 * r)

def expansionFlux (γ m : ℝ) (z : ℝ → ℝ) (r : ℝ) :=
  weight r * (drift r * deriv z r ^ 2 - 2 * m / r ^ 2 * z r * deriv z r +
    correction γ m r * z r ^ 2)

def expanded (γ m c d : ℝ) (z : ℝ → ℝ) (r : ℝ) :=
  weight r * (deriv (deriv z) r ^ 2 +
    (1 + c + (2 + 2 * m - γ ^ 2) / r ^ 2) * deriv z r ^ 2 +
    ((m * (m - 2) - 3 * γ ^ 2 / 4) / r ^ 4 +
      (m * (c - 2) - γ ^ 2 / 2) / r ^ 2 + γ ^ 2 / 4 + d) * z r ^ 2)

theorem drift_has (hr : 0 < r) :
    HasDerivAt drift (-2 / r ^ 2 - 1) r := by
  convert ((hasDerivAt_const r 2).fun_div (hasDerivAt_id' r) hr.ne').fun_sub
    (hasDerivAt_id' r) using 1
  ring

theorem correction_has (hr : 0 < r) (γ m : ℝ) :
    HasDerivAt (correction γ m) (3 * (2 * m + γ ^ 2 / 2) / r ^ 4 -
      γ ^ 2 / (2 * r ^ 2)) r := by
  have h1 := (hasDerivAt_const r (-(2 * m + γ ^ 2 / 2))).fun_div
    ((hasDerivAt_id' r).fun_pow 3) (by positivity)
  have h2 := (hasDerivAt_const r (γ ^ 2)).fun_div
    ((hasDerivAt_const r 2).fun_mul (hasDerivAt_id' r)) (by positivity)
  convert h1.fun_add h2 using 1
  norm_num
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem expansion_has (hz : Smooth z) (hr : 0 < r) (γ m c d : ℝ) :
    HasDerivAt (expansionFlux γ m z)
      (principal γ m c d z r - expanded γ m c d z r) r := by
  have h1 := (drift_has hr).fun_mul ((hz.next.has hr).fun_pow 2)
  have h2 := (hasDerivAt_const r (2 * m)).fun_div
    ((hasDerivAt_id' r).fun_pow 2) (by positivity)
  have h3 := (correction_has hr γ m).fun_mul ((hz.has hr).fun_pow 2)
  convert (weight_has hr).fun_mul ((h1.fun_sub
    ((h2.fun_mul (hz.has hr)).fun_mul (hz.next.has hr))).fun_add h3) using 1
  norm_num [principal, expanded, radial, skew, correction, drift]
  field_simp
  ring

end Fisher.GaussianMode
end FengWangKac.Boltzmann
