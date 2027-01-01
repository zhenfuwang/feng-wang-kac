import FengWangKac.BoltzmannWeakNeighborhoodReference

/-! # Openness under joint perturbation of the exponent and initial law -/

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

theorem perturb (hf : Datum (q₀ 0) C a L) (hq : GlobalClassical b γ₁ q₀)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₁ : VerySoft γ₁)
    (hg : Fisher.SphereGap (unfolded b) Λ₀) (hd : γ₁^2 ≤ 4*Λ₀)
    (hc : γ₁+ν₀ ≤ -2)
    (hp : 3 < P*(3+γ₁+ν₀)) (hq' : P*(3+γ₁) < 3) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X ≥ (1:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ᶠ γ in 𝓝[Ioc (-3:ℝ) (-2)] γ₁, ∀ ⦃Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄
        (hf : Datum f C a L) (hγ : VerySoft γ), γ+ν₀ < -2 →
        Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        HighTail.Weak f P 1 W₀ → moment (2*(n+6)) f ≤ N₀ →
        velocityL1 f (q₀ 0) ≤ δ →
        ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded hγ) ∧
          ∀ t ≥ 0, Decay (q t) P X ∧ velocityL1 (q t) (q₀ t) ≤ ε := by
  obtain ⟨hr,he⟩ := reference hf hq hb h₁ hg hd hc
  obtain ⟨γ₀,γ₂,h₀,h₂,hlt,hgt,hc₀,hp₀,hq₂⟩ := margins h₁ hb.exponent.1 hc hp hq'
  exact stability (hq.regular hf hb h₁) hr he h₁ hlt hgt h₀ h₂ (hlt.trans hgt).le hb hc₀ hp₀ hq₂

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
