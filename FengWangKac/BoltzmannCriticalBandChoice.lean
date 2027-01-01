import FengWangKac.BoltzmannCriticalBandMass
import FengWangKac.BoltzmannCriticalBandReturn

/-! # Choosing an angular band for a prescribed critical mass -/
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

structure Choice (l D ν₀ G P X ε δ J ξ : ℝ) : Prop where
  cut : 0 < δ
  ratio : 1 ≤ J
  discount : 0 < ξ
  gain : G*(π*4/3*δ)+D*32/J*(X*δ^(1-P)) + ξ ≤ bandFloor l ν₀*ε

theorem choice (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hε : 0 < ε) (P X : ℝ) : ∃ δ J ξ, Choice l D ν₀ G P X ε δ J ξ := by
  let a := bandFloor l ν₀*ε/4
  have ha : 0 < a := div_pos (mul_pos (bandFloor_pos hb.lower_pos _) hε) (by norm_num)
  have hG := zero_lt_one.trans_le hg.size
  let δ := a/(G*(π*4/3))
  have hδ : 0 < δ := by unfold δ; positivity
  let J := max 1 (D*32*(X*δ^(1-P))/a)
  have hJ : 1 ≤ J := le_max_left _ _
  refine ⟨δ,J,2*a,hδ,hJ,by positivity,?_⟩
  have h1 : G*(π*4/3*δ) = a := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity)
  have h2 : D*32/J*(X*δ^(1-P)) ≤ a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans_le hJ),mul_comm a]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  rw [h1]
  unfold a at *
  linarith

theorem return_scale (hs : 0 < s) (hr : 0 < r) (hd : 0 < d)
    (hJ : 0 < J) (he : s = J*r/d) (ν₀ D : ℝ) :
    D*s^(-1-ν₀)*(32*r/d) = s^(-ν₀)*(D*32/J) := by
  rw [sub_eq_add_neg (-1:ℝ),Real.rpow_add hs,Real.rpow_neg_one,he]
  field_simp

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
