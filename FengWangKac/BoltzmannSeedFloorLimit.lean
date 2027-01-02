import FengWangKac.BoltzmannSeedFloorGaussian

/-! # A global lower Maxwellian for viscosity paths and physical limits -/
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
namespace Seed
open Relaxation

theorem approximants (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hI : 0 < I) (hδ : 0 < δ) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ),
    ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ (S : Scheme b γ f),
      γ₀ ≤ γ → Fisher.information f ≤ I → moment 2 f ≤ I →
      ∀ᶠ n in atTop, ∀ t ≥ δ, ∀ v, bell c₀ A₀ v ≤ S.path n t v := by
  obtain ⟨c₀,hc,A₀,ha,h⟩ := uniform h₀ hb.lower_pos ν₀ (budget_pos b) hI hδ
  refine ⟨c₀,hc,A₀,ha,?_⟩
  intro γ f S hγ hi he
  filter_upwards [eventual S hb] with n hn
  intro t ht v
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t (hδ.le.trans ht)
  exact h hn ⟨hγ.trans (exponent_range S.below n).1.le,(S.kinetic n).2⟩ (S.gap n)
    (Scheme.square γ n) hu (by rwa [S.initial]) (by rwa [S.initial]) t ⟨ht,le_rfl⟩ v

/-- All positive times after the delay, including any singular times.
The exceptional null set in velocity may depend on the time. -/
theorem physical (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hI : 0 < I) (hδ : 0 < δ) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ),
    ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ₀ ≤ γ → Fisher.information f ≤ I → moment 2 f ≤ I → S.Limit φ u →
      ∀ t ≥ δ, ∀ᵐ v ∂volume, bell c₀ A₀ v ≤ u t v := by
  obtain ⟨c₀,hc,A₀,ha,h⟩ := approximants h₀ hb hI hδ
  refine ⟨c₀,hc,A₀,ha,?_⟩
  intro γ f S φ u hγ hi he hl t ht
  filter_upwards [hl.pointwise t (hδ.le.trans ht)] with v hv
  exact ge_of_tendsto hv ((hl.strict.tendsto_atTop.eventually (h S hγ hi he)).mono
    fun _ hn => hn t ht v)

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
