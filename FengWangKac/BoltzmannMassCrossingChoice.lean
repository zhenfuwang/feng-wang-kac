import FengWangKac.BoltzmannMassCrossingControl
import FengWangKac.BoltzmannMassCrossingTuning

/-! # Choose a common weighted threshold before the radius and moment size -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized

theorem choose (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hκ₀ : 2 ≤ -(γ₀+ν₀)) (hU : 2 ≤ U) (hc : 0 < c₀) (hA : 0 < A₀) :
    ∃ n₁ : ℕ, ∃ ε₀ > (0:ℝ), ∀ ⦃a : ℝ⦄, a ∈ Ioc (0:ℝ) (1/5) →
      ∃ V ≥ (1:ℝ), ∀ M : ℝ, ∃ T₀ ∈ Ioc (0:ℝ) 1, ∀ ⦃γ κ : ℝ⦄,
        VerySoft γ → γ₀ ≤ γ → κ = -(γ+ν₀) → 2 ≤ κ →
        Setup b γ₀ γ ν₀ κ U c₀ A₀ M a ε₀ V T₀ n₁ := by
  have hst := stock_pos hc b U A₀
  have hp := fun {ε : ℝ} (hε : 0 < ε) (n : ℕ) =>
    cascade h₀ hb rfl hκ₀ (by linarith : 1 ≤ U) hst hε n
  obtain ⟨n,ε,hε,h⟩ := tune h₀ hb hκ₀ hU (amount_pos hst) (by norm_num : (0:ℝ) < 12)
    (fixed_supply hc b U A₀) (@hp)
  refine ⟨n,ε,hε,?_⟩
  intro a ha
  obtain ⟨V,hV,hs⟩ := h ha
  refine ⟨V,hV,fun M => ?_⟩
  obtain ⟨T,hT,ht⟩ := hs M
  refine ⟨T,hT,?_⟩
  intro γ κ hγ hg he hk
  have hi := ht hγ hg he hk
  exact ⟨hi.soft,hi.above,hi.angular,hi.critical,hi.coefficient,hc,hA,hi.radius,hi.mechanism⟩

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
