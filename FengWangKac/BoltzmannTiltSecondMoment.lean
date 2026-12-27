import FengWangKac.BoltzmannTiltPartition
import FengWangKac.SharpSmoothProductLaw

/-! # The matching second moment against the product of mixture densities -/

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

def quotient (f : Velocity → ℝ) (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) :=
  (density f Q τ X)^2 / tensorDensity (mixture f Q τ) X

namespace Law
variable (h : Law f Q) (hτ : τ ∈ Ico (0:ℝ) 1)
include h hτ

theorem quotient_eq (X : Configuration n) : quotient f Q τ X =
    (h.dimer hτ n).reference τ X ^ 2 * tensorDensity (mixture f Q τ) X := by
  rw [quotient,← h.reference_eq hτ X,mul_pow,sq (tensorDensity _ _)]
  have hp := tensorDensity_pos (h.mixture_density hτ).pos X
  field_simp

theorem square_test (n : ℕ) :
    Integrable (fun X => (h.dimer hτ n).reference τ X ^ 2)
      (ParticleFisher.law (tensorDensity (mixture f Q τ))) := by
  letI := velocityLaw_prob (h.mixture_density hτ)
  rw [(h.mixture_density hτ).tensor_law]
  exact (((h.dimer hτ n).reference_test _).pow 2).integ (law (velocityLaw _) n)

theorem integrable_quotient (n : ℕ) :
    Integrable (quotient (n := n) f Q τ) := by
  have hg := h.mixture_density hτ
  have he := ParticleFisher.integrable_law (tensorDensity_integrable hg.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hg.pos V).le) (h.square_test hτ n)
  refine he.congr (ae_of_all _ fun X => ?_)
  rw [h.quotient_eq hτ X]
  exact mul_comm _ _

theorem integral_quotient (n : ℕ) :
    (∫ X : Configuration n, quotient f Q τ X) =
    ∫ X, (h.dimer hτ n).reference τ X ^ 2 ∂law (velocityLaw (mixture f Q τ)) n := by
  have hg := h.mixture_density hτ
  have he : law (velocityLaw (mixture f Q τ)) n =
      ParticleFisher.law (tensorDensity (mixture f Q τ)) := (hg.tensor_law _).symm
  rw [he,ParticleFisher.integral_law (tensorDensity_integrable hg.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hg.pos V).le)]
  simp_rw [h.quotient_eq hτ]

theorem second_moment (hc : Controlled Q R L B) (ht : τ ≤ 1/2) (hb : 8*τ*B ≤ 1)
    (hN : 0 < n) (hl : Dimer.level n ≤ R^2) :
    (∫ X : Configuration n, quotient f Q τ X) ≤ exp (Dimer.momentCost (2*L) * R^6) := by
  letI := velocityLaw_prob (h.mixture_density hτ)
  rw [h.integral_quotient hτ n]
  exact (geometry h hc hτ ht hb n).sixth_power (h.row_bound hτ n) hN hc.radius hl
    (h.single_mass hτ).le

theorem logarithmic_moment (hc : Controlled Q R L B) (ht : τ ≤ 1/2) (hb : 8*τ*B ≤ 1)
    (hN : 0 < n) (hl : Dimer.level n ≤ R^2) :
    log (∫ X : Configuration n, quotient f Q τ X) ≤ Dimer.momentCost (2*L) * R^6 := by
  letI := velocityLaw_prob (h.mixture_density hτ)
  rw [h.integral_quotient hτ n]
  exact (geometry h hc hτ ht hb n).log_second (h.row_bound hτ n) hN hc.radius hl
    (h.single_mass hτ).le

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
