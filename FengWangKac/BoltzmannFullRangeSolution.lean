import FengWangKac.BoltzmannFullRangeClassical
import FengWangKac.BoltzmannWeightedEndpointRegular

/-! # Classical regularity off a compact exceptional set, including the second endpoint -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Smoothing
namespace FullRange
open Viscosity.ApproximationHeight
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {κ Λ : ℝ} {E J₀ : Set ℝ}

/-- No lower bound on the angular exponent relative to the supercriticality
gap is required for this conclusion. The exceptional set is intrinsic. -/
theorem regular_parts (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) :
    ∃ (S : Scheme b γ f) (φ : ℕ → ℕ) (u : ℝ → Velocity → ℝ), S.Limit φ u ∧
      DissipativeSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      IsCompact (singular u) ∧
      (-2 ≤ γ+2*ν₀ → volume (singular u) = 0) ∧
      ClassicalOutside b γ u ∧
      ∀ E : Set ℝ, IsCompact E → E ⊆ smoothTimes u →
        Strongly E (S.path ∘ φ) u ∧ Strongly E (rates S φ) (op b γ u u) := by
  have hν : ν₀ < 1 := by linarith [hγ.1]
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc.le
  obtain ⟨φ,u,h⟩ := S.limit_exists
  have hu := version_limit h
  exact ⟨S,φ,_,hu,hu.dissipative,hu.relaxes hb,TailRegularity.compact hu hb hc.le,
    WeightedEndpoint.null_through_endpoint hu hb hc,classical_solution hν hb h,
    fun _ => convergence hν hb h⟩

/-- On the second endpoint there is one open set of full measure on which
all the velocity and time derivatives exist simultaneously. -/
theorem endpoint (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+2*ν₀ = -2) :
    IsOpen (smoothTimes (version S φ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), t ∈ smoothTimes (version S φ)) ∧
      ClassicalOutside b γ (version S φ) := by
  have hc : γ+ν₀ < -2 := by linarith [hb.exponent.1]
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have hv := version_limit h
  refine ⟨regular_open hb hv,?_,classical_solution hν hb h⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    WeightedEndpoint.regular_ae hv hb hc he.ge] with t ht ht'
  exact ⟨ht,fun hn => hn.2 ht'⟩

end FullRange
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
