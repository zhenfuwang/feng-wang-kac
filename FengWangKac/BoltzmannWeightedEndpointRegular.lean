import FengWangKac.BoltzmannWeightedEndpointLimit
import FengWangKac.BoltzmannSuperlevelSingular
import FengWangKac.BoltzmannHSUrRegularity

/-! # Almost-everywhere regularity on the second critical line -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedEndpoint

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
open Fisher.LocalCap
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open PolynomialLimit
variable {x : Velocity}
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

open Partial Partial.Smoothing LocalMass LocalMass.Kato LocalMass.Kato.InteriorTrace

/-- On the line γ + 2ν = −2 the weighted endpoint is exactly the inverse
moment entering the one-slice regularity criterion. -/
theorem regular_of_finite (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+2*ν₀ = -2) (hn : Admissible (2+ν₀) ν₀ n)
    (ht : 0 < t) (h : limitCost (n+1+21) S φ t ≠ ⊤) :
    LocallyBounded u t := by
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  obtain ⟨R,hR,hr⟩ := bounds (n+1) hl hb hν t
  refine (Superlevel.regular_inverse_iff hl hb (by linarith : 2+ν₀ = -(γ+ν₀))
    (by linarith [hb.exponent.1]) hn ht).mpr ?_
  exact ⟨R*major (n+1) S φ t,(mul_pos hR (major_pos _ _ _ _)).le,
    fun x => (hr t (right_mem_Ioc.mpr ht) h x).2⟩

theorem forced_loss (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+2*ν₀ = -2) (hn : Admissible (2+ν₀) ν₀ n)
    (ht : t ∈ singular u) :
    limitCost (n+1+21) S φ t = ⊤ :=
  of_not_not fun hh => ht.2 (regular_of_finite hl hb he hn ht.1 hh)

/-- One null set works for all velocity balls, including balls whose centers
escape to infinity. No pointwise regularity of the limiting density is assumed. -/
theorem singular_null (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+2*ν₀ = -2) : volume (singular u) = 0 := by
  obtain ⟨n,hn⟩ := admissible_exists
    (show 2+ν₀ ∈ Ico (2:ℝ) 3 from ⟨by linarith [hb.exponent.1],by linarith [S.soft.1]⟩)
    (show ν₀ ∈ Ioo (0:ℝ) 1 from ⟨hb.exponent.1,by linarith [S.soft.1]⟩)
  have hh (m : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) m →
      limitCost (n+1+21) S φ t ≠ ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).mp (finite_cost _ S φ (Nat.cast_nonneg m))
  suffices hx : ∀ᵐ t ∂volume, t ∉ singular u by simpa using ae_iff.mp hx
  filter_upwards [ae_all_iff.mpr hh] with t ht
  intro hs
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact ht m ⟨hs.1,hm⟩ (forced_loss hl hb he hn hs)

theorem null_through_endpoint (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 ≤ γ+2*ν₀) : volume (singular u) = 0 := by
  rcases he.eq_or_lt with he|he
  · exact singular_null hl hb he.symm
  obtain ⟨_,_,h⟩ := Balance.make S.soft hc he
  exact (singular_bounds h hb hl).2.1

theorem regular_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 ≤ γ+2*ν₀) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), LocallyBounded u t := by
  have hn : ∀ᵐ t ∂volume, t ∉ singular u := by
    rw [ae_iff]
    simpa using null_through_endpoint hl hb hc he
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hn] with t ht ht'
  exact of_not_not fun h => ht' ⟨ht,h⟩

end WeightedEndpoint
end Continuation.Viscosity
end FengWangKac.Boltzmann
