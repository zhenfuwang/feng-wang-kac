import FengWangKac.BoltzmannEntropyCompactRemove

/-! # A uniform translation estimate against the Maxwell gain law -/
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
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

abbrev gain (b : Angular) (f : Velocity → ℝ) :=
  gainLaw b (velocityLaw f) (velocityLaw f)

theorem gain_translation (hb : b.Cutoff) (hfold : b.Folded) (I M : ℝ) (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ ⦃f : Velocity → ℝ⦄ ⦃c C a A L : ℝ⦄, LogSlice f c C a A L →
      (∀ v, f v ≤ M) → moment 2 f ≤ I → ∀ z : Velocity, ‖z‖ ≤ r →
      |(∫ v, f (v-z) ∂gain b f) - ∫ v, f v ∂gain b f| ≤ ε := by
  obtain ⟨r,hr,h⟩ := cross_estimate hb hfold I (M/factor) (div_pos hε factor_pos)
  refine ⟨r,hr,?_⟩
  intro f c C a A L hf hu hi z hz
  haveI := velocityLaw_prob hf.density
  haveI := gainLaw_prob (μ := velocityLaw f) (ν := velocityLaw f) hb
  exact (remove hf (h _ (moment_bound hf hi) (square_integral hf.density hu) z hz)).trans_eq
    (mul_div_cancel₀ _ factor_pos.ne')

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
