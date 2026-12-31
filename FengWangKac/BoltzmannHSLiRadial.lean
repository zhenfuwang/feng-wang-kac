import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Radial Gaussian number operator and the inverse-power conjugation -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


/-- Smoothness only away from the origin accommodates nonintegral conjugating powers. -/
def Smooth (h : ℝ → ℝ) := ContDiffOn ℝ ∞ h (Ioi 0)

theorem Smooth.next (hh : Smooth h) : Smooth (deriv h) :=
  ContDiffOn.deriv_of_isOpen hh isOpen_Ioi (by simp)

theorem Smooth.has (hh : Smooth h) (hr : 0 < r) : HasDerivAt h (deriv h r) r :=
  ((ContDiffOn.differentiableOn hh (by simp)).differentiableAt
    (isOpen_Ioi.mem_nhds hr)).hasDerivAt

theorem Smooth.cont (hh : Smooth h) : ContinuousOn h (Ioi 0) :=
  ContDiffOn.continuousOn hh

/-- Unnormalized radial Gaussian measure in dimension three. -/
def weight (r : ℝ) := r ^ 2 * exp (-(r ^ 2) / 2)

def drift (r : ℝ) := 2 / r - r

theorem weight_pos (hr : 0 < r) : 0 < weight r := by
  unfold weight
  positivity

theorem weight_has (hr : 0 < r) : HasDerivAt weight (weight r * drift r) r := by
  have hi := (hasDerivAt_id' r).fun_pow 2
  convert hi.fun_mul (hi.neg.div_const 2).exp using 1
  simp only [weight, drift, Pi.neg_apply, Nat.cast_ofNat, show 2 - 1 = (1:ℕ) from rfl]
  field_simp
  ring

/-- Radial part of the Gaussian number operator on a spherical harmonic
with Laplace eigenvalue ℓ. -/
def radial (ℓ : ℝ) (h : ℝ → ℝ) (r : ℝ) :=
  -deriv (deriv h) r - drift r * deriv h r + ℓ / r ^ 2 * h r

/-- Skew summand of the conjugated number operator. -/
def skew (γ : ℝ) (h : ℝ → ℝ) (r : ℝ) :=
  γ * (deriv h r / r + (1 / r ^ 2 - 1) / 2 * h r)

def twist (γ : ℝ) (h : ℝ → ℝ) (r : ℝ) := r ^ (γ / 2) * h r

theorem Smooth.rad (hh : Smooth h) (ℓ : ℝ) : Smooth (radial ℓ h) := by
  have h0 : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun _ hr => ne_of_gt hr
  have h1 := hh.next
  have h2 := h1.next
  unfold Smooth at *
  unfold radial drift
  fun_prop (disch := intro x hx; have := h0 x hx; positivity)

theorem Smooth.tw (hh : Smooth h) (γ : ℝ) : Smooth (twist γ h) := by
  unfold Smooth at *
  unfold twist
  fun_prop (disch := intro x hx; exact ne_of_gt hx)

private lemma power_has (hr : 0 < r) (p : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ p) (r ^ p * p / r) r := by
  convert (hasDerivAt_id' r).rpow_const (p := p) (Or.inl hr.ne') using 1
  rw [Real.rpow_sub_one hr.ne']
  ring

theorem twist_deriv (hh : Smooth h) (hr : 0 < r) (γ : ℝ) :
    deriv (twist γ h) r =
      r ^ (γ / 2) * (deriv h r + γ / (2 * r) * h r) := by
  unfold twist
  rw [((power_has hr (γ / 2)).fun_mul (hh.has hr)).deriv]
  ring

theorem twist_deriv_two (hh : Smooth h) (hr : 0 < r) (γ : ℝ) :
    deriv (deriv (twist γ h)) r =
      r ^ (γ / 2) * (deriv (deriv h) r + γ / r * deriv h r +
        γ * (γ - 2) / (4 * r ^ 2) * h r) := by
  have he : deriv (twist γ h) =ᶠ[𝓝 r]
      fun s => s ^ (γ / 2) * (deriv h s + γ / (2 * s) * h s) := by
    filter_upwards [isOpen_Ioi.eventually_mem hr] with s hs using twist_deriv hh hs γ
  have hq := (hasDerivAt_const r γ).fun_div
    ((hasDerivAt_const r 2).fun_mul (hasDerivAt_id' r)) (by positivity)
  rw [he.deriv_eq, ((power_has hr (γ / 2)).fun_mul
    ((hh.next.has hr).fun_add (hq.fun_mul (hh.has hr)))).deriv]
  field_simp
  ring

/-- Conjugation gives a symmetric radial operator with a shifted angular
coefficient, and a skew first-order perturbation. -/
theorem conjugation (hh : Smooth h) (hr : 0 < r) (γ ℓ : ℝ) :
    twist γ (radial ℓ h) r = radial (ℓ - γ ^ 2 / 4) (twist γ h) r +
      skew γ (twist γ h) r := by
  change r ^ (γ / 2) * radial ℓ h r = _
  unfold radial skew drift
  rw [twist_deriv_two hh hr, twist_deriv hh hr]
  unfold twist
  field_simp
  ring

end Fisher.GaussianMode
end FengWangKac.Boltzmann
