import FengWangKac.BoltzmannAdaptivePotential

/-! # Paying the frozen collision and displacement errors at their own scales -/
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

def price (G C : ℝ) := 20000000*G + C*G

theorem price_pos (hG : 1 ≤ G) (hC : 1 ≤ C) : 0 < price G C := by
  have hg := zero_lt_one.trans_le hG
  have hc := zero_lt_one.trans_le hC
  unfold price
  positivity

theorem charge (hG : 1 ≤ G) (hC : 1 ≤ C) (hL : 256 ≤ L) (hQ : 256 ≤ Q)
    (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    variationCost 1 G (aperture L Q) L ν₀ + C*G*(aperture L Q/Q) ≤
      price G C * (L^(-saving ν₀) + Q^(-saving ν₀)) := by
  have hg := zero_lt_one.trans_le hG
  have hc := zero_lt_one.trans_le hC
  have hl : 0 < L := by linarith
  have hq : 0 < Q := by linarith
  obtain ⟨ha,hb,hd⟩ := aperture_small hL hQ hν
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add ha hb) hg.le
  have h₂ := mul_le_mul_of_nonneg_left hd (mul_pos hc hg).le
  unfold price variationCost
  linarith only [h₁,h₂,show 0 ≤ C*G*L^(-saving ν₀) by positivity,
    show 0 ≤ G*Q^(-saving ν₀) by positivity]

theorem scaling (hd : 0 < d) (hr : 0 < r) (α κ Q : ℝ) :
    ((d/r)^(-α)+Q^(-α))*d^(-κ) =
      r^α*d^(-(κ+α)) + Q^(-α)*d^(-κ) := by
  rw [add_mul,Real.div_rpow hd.le hr.le,Real.rpow_neg hr.le,
    div_inv_eq_mul,neg_add,Real.rpow_add hd (-κ)]
  ring

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
