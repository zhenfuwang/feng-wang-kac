import FengWangKac.BoltzmannHSLiRadial

/-! # Green identities for the conjugated Gaussian number operator -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


def greenFlux (γ : ℝ) (z x : ℝ → ℝ) (r : ℝ) :=
  weight r * (x r * deriv z r - z r * deriv x r + γ / r * x r * z r)

def firstFlux (γ : ℝ) (z : ℝ → ℝ) (r : ℝ) :=
  weight r * (γ / (2 * r) * z r ^ 2 - z r * deriv z r)

/-- Weighted Green identity. The adjoint reverses the sign of the skew term. -/
theorem green_has (hz : Smooth z) (hx : Smooth x) (hr : 0 < r) (γ m : ℝ) :
    HasDerivAt (greenFlux γ z x) (weight r *
      (z r * (radial m x r + skew γ x r) -
        (radial m z r - skew γ z r) * x r)) r := by
  have hq := (hasDerivAt_const r γ).fun_div (hasDerivAt_id' r) hr.ne'
  convert (weight_has hr).fun_mul ((((hx.has hr).fun_mul (hz.next.has hr)).fun_sub
    ((hz.has hr).fun_mul (hx.next.has hr))).fun_add
      ((hq.fun_mul (hx.has hr)).fun_mul (hz.has hr))) using 1
  unfold radial skew drift
  field_simp
  ring

theorem first_has (hz : Smooth z) (hr : 0 < r) (γ m : ℝ) :
    HasDerivAt (firstFlux γ z) (weight r *
      (z r * (radial m z r + skew γ z r) -
        (deriv z r ^ 2 + m / r ^ 2 * z r ^ 2))) r := by
  have hq := (hasDerivAt_const r γ).fun_div
    ((hasDerivAt_const r 2).fun_mul (hasDerivAt_id' r)) (by positivity)
  convert (weight_has hr).fun_mul
    ((hq.fun_mul ((hz.has hr).fun_pow 2)).fun_sub
      ((hz.has hr).fun_mul (hz.next.has hr))) using 1
  norm_num [radial, skew, drift]
  field_simp
  ring

/-- Original weighted polynomial in the Gaussian number operator.
The angular eigenvalue is ℓ, and c and d absorb the center Hermite degree. -/
def production (γ ℓ c d : ℝ) (h : ℝ → ℝ) (r : ℝ) :=
  weight r * r ^ γ * h r *
    (radial ℓ (radial ℓ h) r + c * radial ℓ h r + d * h r)

def principal (γ m c d : ℝ) (z : ℝ → ℝ) (r : ℝ) :=
  weight r * (radial m z r ^ 2 - skew γ z r ^ 2 +
    c * (deriv z r ^ 2 + m / r ^ 2 * z r ^ 2) + d * z r ^ 2)

def operatorFlux (γ ℓ c : ℝ) (h : ℝ → ℝ) (r : ℝ) :=
  greenFlux γ (twist γ h) (twist γ (radial ℓ h)) r + c * firstFlux γ (twist γ h) r

private theorem production_twist (hr : 0 < r) (γ ℓ c d : ℝ) (h : ℝ → ℝ) :
    production γ ℓ c d h r = weight r * twist γ h r *
      (twist γ (radial ℓ (radial ℓ h)) r + c * twist γ (radial ℓ h) r +
        d * twist γ h r) := by
  have hp : r ^ γ = r ^ (γ / 2) * r ^ (γ / 2) := by
    rw [← Real.rpow_add hr]
    ring_nf
  unfold production twist
  rw [hp]
  ring

theorem operator_has (hh : Smooth h) (hr : 0 < r) (γ ℓ c d : ℝ) :
    HasDerivAt (operatorFlux γ ℓ c h)
      (production γ ℓ c d h r -
        principal γ (ℓ - γ ^ 2 / 4) c d (twist γ h) r) r := by
  have h₂ := green_has (hh.tw γ) ((hh.rad ℓ).tw γ) hr γ (ℓ - γ ^ 2 / 4)
  have h₁ := first_has (hh.tw γ) hr γ (ℓ - γ ^ 2 / 4)
  rw [← conjugation (hh.rad ℓ) hr γ ℓ, conjugation hh hr γ ℓ] at h₂
  rw [← conjugation hh hr γ ℓ] at h₁
  convert h₂.fun_add ((hasDerivAt_const r c).fun_mul h₁) using 1
  rw [production_twist hr, conjugation hh hr γ ℓ]
  unfold principal
  ring

end Fisher.GaussianMode
end FengWangKac.Boltzmann
