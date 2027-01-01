import FengWangKac.BoltzmannLocalFisherAverage

/-! # The two independent spatial scales in the local excess estimate -/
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
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

def amount (H K κ : ℝ) := 2*(K*H^(κ-3))/(π*4/3)

theorem amount_pos (hH : 0 < H) (hK : 0 < K) (κ : ℝ) :
    0 < amount H K κ := by unfold amount; positivity

theorem threshold (hH : 0 < H) (hr : 0 < r) (κ K : ℝ) :
    K*(H*r)^κ = π*4/3*(H*r)^3*(amount H K κ*r^(κ-3)/2) := by
  unfold amount
  rw [Real.mul_rpow hH.le hr.le,Real.rpow_sub hH,Real.rpow_sub hr,
    Real.rpow_ofNat,Real.rpow_ofNat,mul_pow]
  have := Real.pi_pos
  field_simp

theorem Increment.scaled (hi : Increment f κ α X) (hf : Density f)
    (hx : 0 ≤ X) (ha : 0 ≤ α) (hr : 0 < r) (hH : 0 < H) (hR : H ≤ R)
    (hm : ∀ v, (∫ w in closedBall v (H*r), f w) ≤ K*(H*r)^κ)
    (hd : amount H K κ ≤ δ) (x : Velocity) :
    (∫ v in closedBall x (R*r), Superlevel.excess (δ*r^(κ-3)) f v) ≤
      2*X*R^(κ-α)*H^α*r^κ := by
  have hR' := hH.trans_le hR
  refine (hi.excess hf hx ha (mul_pos hH hr) (mul_le_mul_of_nonneg_right hR hr.le)
    (fun v => (hm v).trans ?_) x).trans_eq ?_
  · rw [threshold hH hr]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (by positivity)) zero_le_two) (by positivity)
  rw [Real.mul_rpow hR'.le hr.le,Real.mul_rpow hH.le hr.le]
  have h₁ := (Real.rpow_add hr (κ-α) α).symm
  rw [sub_add_cancel] at h₁
  rw [← h₁]
  ring

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
