import FengWangKac.BoltzmannLandingGlobal
import FengWangKac.BoltzmannMixedDensityGlobal

/-! # A regularity criterion using only the absence of persistent cap peaks -/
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
namespace MassWindows
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)

theorem from_exclusion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : s ∈ Ico (0:ℝ) T)
    (h : Exclusion u s T (-γ-ν₀) ν₀) : Partial.LocallyBounded u T := by
  obtain ⟨τ,h₁,h₂⟩ := exists_between hs.2
  obtain ⟨K,hm⟩ := h.mass hl hb (by ring) (by linarith) hs.1 h₁
  exact Landing.regular hl hb hc ⟨hs.1.trans h₁.le,h₂⟩ hm

theorem persistent (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : s ∈ Ico (0:ℝ) T)
    (h : ¬ Partial.LocallyBounded u T) :
    ∃ d > (0:ℝ), ∃ᶠ K in atTop, ∃ r ∈ Ioc (0:ℝ) 1, ∃ t ≤ T,
      s ≤ t-d*r^ν₀/K ∧
      (∀ z ∈ Ioo (t-d*r^ν₀/K) t, ∀ R ≥ 2*r, CapMass.path u R z ≤ K*R^(-γ-ν₀)) ∧
      (∀ z ∈ Ioo (t-d*r^ν₀/K) t, K*r^(-γ-ν₀)/2 < CapMass.path u r z) := by
  have hn : ¬ Exclusion u s T (-γ-ν₀) ν₀ := fun h₁ => h (from_exclusion hl hb hc hs h₁)
  unfold Exclusion at hn
  push Not at hn
  obtain ⟨d,hd,hh⟩ := hn
  refine ⟨d,hd,fun he => hh ?_⟩
  filter_upwards [he] with K hK
  push Not at hK
  exact hK

end MassWindows
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
