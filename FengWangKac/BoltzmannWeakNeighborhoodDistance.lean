import FengWangKac.BoltzmannWeakNeighborhoodInterval
import FengWangKac.BoltzmannHSLjContinuity

/-! # Finite time tracking without bounds on the perturbed peak -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

theorem track (hq : Regular b γ₁ q₀)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₁ : VerySoft γ₁)
    (h₀ : VerySoft γ₀) (hs : 0 < s) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ γ in 𝓝[Ioc (-3:ℝ) (-2)] γ₁,
      ∀ ⦃T c C a A L : ℝ⦄ ⦃u₀ : ℝ → Velocity → ℝ⦄, VerySoft γ → γ₀ ≤ γ →
        LogSolution b γ u₀ T c C a A L → velocityL1 (u₀ 0) (q₀ 0) ≤ δ →
        ∀ t ∈ Icc 0 (min T s), velocityL1 (u₀ t) (q₀ t) ≤ ε := by
  obtain ⟨c,K,r,A,B,hq'⟩ := hq s hs.le
  obtain ⟨δ,hδ,hd⟩ := Stability.distance (regular_path hq' hb.folded h₁) hb.folded h₁ h₀ hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [exponent_continuity hb.folded h₁ (secondPrice K r B 8) hδ] with γ he
  intro T c C a A L u₀ hγ hge hu hi
  exact hd hγ hge (fun t ht => he _ (slice_second (hq'.slice t ht) 8))
    (regular_path (restrict_solution hu (show min T s ∈ Icc (0:ℝ) T from
      ⟨le_min hu.time hs.le,min_le_left _ _⟩)) hb.folded hγ) (min_le_right _ _) hi

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
