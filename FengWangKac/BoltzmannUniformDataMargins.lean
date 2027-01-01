import FengWangKac.BoltzmannUniformDataGlobal

/-! # A strictly supercritical lower kinetic endpoint for prescribed smoothing order -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling.UniformData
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
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}
variable {γ₂ γ₃ I₀ J₀ J₁ M₂ c₃ d₆ : ℝ} {j₁ m₃ i₀ i₁ : ℕ}
open Neighborhood (power_mono prices_common rate_uniform)

theorem margins (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hP : 3 < P) (hq : P*(1-ν₀) < 3)
    (hα : 1-P*(1-ν₀)/3 < α) (hu : 3*α < ν₀*P) :
    ∃ γ₀ γ₂, VerySoft γ₀ ∧ VerySoft γ₂ ∧ γ₀ < γ₂ ∧ γ₂+ν₀ = -2 ∧
      γ₀+ν₀ < -2 ∧ 3 < P*(3+γ₀+ν₀) ∧ P*(3+γ₂) < 3 ∧
      1-P*(1+γ₀/3) < α := by
  have hp : 0 < P := by linarith only [hP]
  obtain ⟨γ₀,h₀,h₂⟩ := exists_between
    (max_lt (by linarith only [hν] : (-3:ℝ) < -2-ν₀)
      (show 3*(1-α)/P-3 < -2-ν₀ by
        rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
        linarith only [hα]))
  obtain ⟨hr,he⟩ := max_lt_iff.mp h₀
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hp] at he
  have hz : -2-ν₀ ≤ -2 := by linarith only [hb.exponent.1]
  exact ⟨γ₀,-2-ν₀,⟨hr,h₂.le.trans hz⟩,⟨hr.trans h₂,hz⟩,h₂,by ring,by linarith only [h₂],
    by linarith only [he,hu],by linarith only [hq],by linarith only [he]⟩

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
