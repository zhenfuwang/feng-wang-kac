import FengWangKac.BoltzmannAdaptiveBarrier

/-! # Integrating the single tail test at the enlarged radius -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

theorem enlarge (hα : 0 < α) (hk : 0 < κ) (hν : 0 < ν₀)
    (hP : P = 2+α*(κ+ν₀)) (hτ : 0 < τ) (X : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 2*X*(ε^(-α))^ν₀*(ε^(-α))^κ ≤
      (ε^(2:ℝ))^(1-P)*(τ*ε) := by
  have h := (((Power.const (2*X)).mul (Power.nested (-α) ν₀)).mul
    (Power.nested (-α) κ)).small (δ := 2*(1-P)+1)
    (by rw [hP]; linarith [mul_pos hα (add_pos hk hν)])
  filter_upwards [h τ hτ,self_mem_nhdsWithin] with ε hx hε
  have he := mem_Ioi.mp hε
  rw [Real.rpow_add he,Real.rpow_one,Real.rpow_mul he.le] at hx
  exact hx.trans_eq (by ring)

theorem Averages.enlarged (h : Averages u κ ν₀ T X r₀) (hν : 0 < ν₀)
    (hα : 0 < α) (he : -α*(κ-3) = 2) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (ha : ε^(-α)*r ≤ r₀) (ht : t ≤ T)
    (hs : T-s ≤ r^ν₀) (hst : s ≤ t) (hd : t-s = τ*ε*r^ν₀)
    (hx : 2*X*(ε^(-α))^ν₀*(ε^(-α))^κ ≤ (ε^(2:ℝ))^(1-P)*(τ*ε)) :
    (∫ z in Ioc s t, Superlevel.tail (ε^(2:ℝ)*r^(κ-3)) (u z)) ≤
      1*(ε^(2:ℝ))^(1-P)*r^κ*(t-s)/2 := by
  have hp := hε.1
  have hw : 1 ≤ ε^(-α) := (Real.rpow_zero _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hp hε.2 (by linarith))
  have h₁ := Real.rpow_le_rpow hr.le (le_mul_of_one_le_left hr.le hw) hν.le
  have h₂ := h.total _ ⟨by positivity,ha⟩ s t (by linarith) hst ht
  simp only [Real.mul_rpow (show 0 ≤ ε^(-α) by positivity) hr.le] at h₂
  rw [← Real.rpow_mul hp.le,he] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hx (show 0 ≤ r^κ*r^ν₀ by positivity)
  rw [hd]
  linarith only [h₂,h₃]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
