import FengWangKac.BoltzmannSeedWeightEndpoint

/-! # Transfer of the common endpoint estimates using eventual bounds -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

open PolynomialLimit
open Fisher.LocalCap.Nested.Endpoint.Polynomial WeightedEndpoint

theorem transfer (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (j : ℕ) (hI : 0 < I) :
    ∃ i : ℕ, ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ R > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(i+6)) f ≤ N → S.Limit φ u →
      ∀ t ≥ δ, limitCost (j+21) S φ t ≠ ⊤ → ∀ x,
        Expected volume (WeightedEndpoint.gradientCost j (canonical (u t)) x ν₀)
          (R*WeightedEndpoint.major j S φ t) ∧
        Expected volume (potential j (u t) x (2+ν₀)) (R*WeightedEndpoint.major j S φ t) := by
  obtain ⟨i,hi⟩ := endpoint_paths h₀ hb hν j hI
  refine ⟨i,fun δ hδ N => ?_⟩
  obtain ⟨R,hR,hr⟩ := hi δ hδ N
  refine ⟨R,hR,?_⟩
  intro γ f S φ u hγ hi he hm hl t ht hc x
  have ht₀ := hδ.trans_le ht
  have hx := hl.strict.tendsto_atTop.eventually (hr S hγ hi he hm)
  have hh := (cost_frequently (j+21) S ht₀ hc).and_eventually hx
  have he' (n : ℕ) (hn : PolynomialLimit.dissipation (j+21) S (φ n) t ≤
      1+(limitCost (j+21) S φ t).toReal) :
      R*(1+PolynomialLimit.dissipation (j+21) S (φ n) t) ≤ R*WeightedEndpoint.major j S φ t := by
    apply mul_le_mul_of_nonneg_left _ hR.le
    unfold WeightedEndpoint.major
    linarith only [hn]
  obtain ⟨_,_,h⟩ := UniformScore.global_scheme j S hb hν
  refine ⟨gradient_lsc j hl ht₀.le (hl.canonical_slice ht₀.le)
    (mul_pos hR (major_pos _ _ _ _)).le (hh.mono fun n hn => ?_),
    mass_lsc j hl ht₀.le (fun n => (h (φ n) t ht₀.le x).2.integrable)
      (hh.mono fun n hn => (hn.2 t ht x).2.trans (he' n hn.1))⟩
  have heq : (fun v => ‖S.gradients φ t n v‖^2) = FisherAt (S.path (φ n) t) :=
    funext (half_eq (S.positive _ ht₀.le))
  rw [WeightedEndpoint.gradientCost,heq]
  exact (hn.2 t ht x).1.trans (he' n hn.1)

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
