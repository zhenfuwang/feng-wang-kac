import FengWangKac.BoltzmannDimerScale
import FengWangKac.BoltzmannGaussianApproximation

/-! # A bounded pair tilt and its one-particle mixture -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt

def partner (f : Velocity → ℝ) (Q : Pair → ℝ) (x : Velocity) :=
  ∫ y, Q (x,y) ∂velocityLaw f

def relative (f : Velocity → ℝ) (Q : Pair → ℝ) (τ : ℝ) (x : Velocity) :=
  1-τ + τ * partner f Q x

def mixture (f : Velocity → ℝ) (Q : Pair → ℝ) (τ : ℝ) (x : Velocity) :=
  relative f Q τ x * f x

/-- Q is the likelihood of the replacement pair under the original product law. -/
structure Law (f : Velocity → ℝ) (Q : Pair → ℝ) : Prop where
  density : PositiveDensity f
  measurable : Measurable f
  test : Test Q
  nonneg : ∀ p, 0 ≤ Q p
  symm : ∀ p, Q p.swap = Q p
  mass : (∫ x, partner f Q x ∂velocityLaw f) = 1

namespace Law

variable (h : Law f Q)
include h

theorem partner_test : Test (partner f Q) := by
  letI := velocityLaw_prob h.density
  exact h.test.int _

theorem partner_nonneg (x : Velocity) : 0 ≤ partner f Q x :=
  integral_nonneg fun _ => h.nonneg _

theorem relative_test (τ : ℝ) : Test (relative f Q τ) :=
  (Test.const _).add ((Test.const _).mul h.partner_test)

theorem relative_lower (hτ : 0 ≤ τ) (x : Velocity) : 1 - τ ≤ relative f Q τ x :=
  le_add_of_nonneg_right (mul_nonneg hτ (h.partner_nonneg _))

theorem relative_pos (hτ : τ ∈ Ico (0:ℝ) 1) (x : Velocity) : 0 < relative f Q τ x :=
  (sub_pos.mpr hτ.2).trans_le (h.relative_lower hτ.1 x)

theorem mixture_meas (τ : ℝ) : Measurable (mixture f Q τ) :=
  (h.relative_test τ).meas.mul h.measurable

theorem mixture_density (hτ : τ ∈ Ico (0:ℝ) 1) : PositiveDensity (mixture f Q τ) := by
  letI := velocityLaw_prob h.density
  refine ⟨fun x => mul_pos (h.relative_pos hτ x) (h.density.pos x),?_⟩
  rw [show (∫ x, mixture f Q τ x) = ∫ x, relative f Q τ x ∂velocityLaw f from
    (velocityLaw_integral h.density _).symm]
  unfold relative
  rw [integral_add (integrable_const _) ((h.partner_test.integ _).const_mul τ),
    integral_const_mul,h.mass,integral_const]
  simp

theorem integrate (hτ : τ ∈ Ico (0:ℝ) 1) (g : Velocity → ℝ) :
    (∫ x, g x ∂velocityLaw (mixture f Q τ)) =
      ∫ x, g x * relative f Q τ x ∂velocityLaw f := by
  rw [velocityLaw_integral (h.mixture_density hτ),velocityLaw_integral h.density]
  simp_rw [mixture,mul_assoc]

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
