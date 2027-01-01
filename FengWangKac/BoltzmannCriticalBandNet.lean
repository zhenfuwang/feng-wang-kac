import FengWangKac.BoltzmannCriticalBandChoice

/-! # Net loss at critical cap mass for each distant collision partner -/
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

theorem net (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hw : BalanceTail.Decay f P X)
    (he : (κ-3)*(1-P) = κ) (hc : Choice l D ν₀ G P X ε δ J ξ)
    (hr : 0 < r) (hd : 0 < ‖x-w‖) (hs : s = J*r/‖x-w‖) (hu : 2*s ≤ 1)
    (hz : ε*r^κ ≤ sample (CapMass.cap r) f x) :
    (∫ σ, ribbon b (incoming (x,w)) s σ *
      LocalMass.step (1+‖x‖) (CapMass.cap r) f x w σ ∂surface) ≤
      -(s^(-ν₀)*(ξ*r^κ)) := by
  have hj := zero_lt_one.trans_le hc.ratio
  have hs' : 0 < s := by rw [hs]; positivity
  have hd' := hb.upper_pos
  have hδ := hc.cut
  have hi := net_return hb hg hf (show 0 < δ*r^(κ-3) by positivity) hs' hu hd hr
  rw [scaled_volume hr,return_scale hs' hr hd hj hs] at hi
  refine hi.trans ((sub_le_sub
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (scaled_tail hw he hδ hr) (by positivity)))
    (mul_le_mul_of_nonneg_left hz (mul_nonneg (bandFloor_pos hb.lower_pos _).le
      (by positivity)))).trans ?_)
  have h := mul_le_mul_of_nonneg_left hc.gain (show 0 ≤ s^(-ν₀)*r^κ by positivity)
  linarith only [h]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
