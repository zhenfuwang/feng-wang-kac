import FengWangKac.BoltzmannCriticalBandComparison

/-! # A short interval absorbs the running maximum of the pressure -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem duration (hC : 0 ≤ C) : ∃ τ > (0:ℝ), C*τ ≤ 1/2 := by
  refine ⟨1/(2*(C+1)),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem absorb (hc : 0 ≤ c) (hH : 0 ≤ H) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hF : 0 ≤ F) (hτ : c*H*τ ≤ 1/2) (ht : t ≤ τ*r) (hr : 0 < r)
    (h : B ≤ 1 + 2*F*P + c*(H*(1+B)*t)/r) :
    1+B ≤ (4+4*F)*(1+P) := by
  have hh : c*(H*(1+B)*t)/r ≤ (1+B)/2 := by
    apply (div_le_iff₀ hr).mpr
    have h₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ c*H*(1+B) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hτ (show 0 ≤ (1+B)*r by positivity)
    linarith only [h₁,h₂]
  linarith only [h,hh,hP,hF]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
