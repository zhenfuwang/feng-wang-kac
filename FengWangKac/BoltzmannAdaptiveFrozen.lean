import FengWangKac.BoltzmannAdaptivePrice

/-! # A one-partner estimate at a localized maximum with no pressure hypothesis -/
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

theorem frozen (hg : Charges b ν₀ G) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hf : Density f) (hr : 0 < r)
    (hc : Growth f κ K r) (hu : κ ≤ 3) (hQ : 0 < Q)
    (hx : Peak n (Q*r) r y f x) (hs : Slope n C)
    (haq : A ≤ Q) (hA : 2 ≤ A) (hL : 16*A ≤ L) (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ (CapMass.cap r) f x w) ≤
      (variationCost 1 G A L ν₀ + C*G*(A/Q)) * (K*r^κ) * (‖x-w‖^(γ+ν₀)*f w) := by
  have ha : 1 ≤ A := by linarith
  have hp' := hc.pos
  have hC := zero_lt_one.trans_le hs.size
  have hpro : 0 ≤ C*(K*r^κ) := by positivity
  have hshift := hx.shift hf hr hQ hs (hc.cap hr x)
  have hd' : 0 < ‖x-w‖ := (mul_pos (by linarith : 0 < L) hr).trans_le hd
  have hp := CapMass.probe_cap hr
  have hi := mul_le_mul_of_nonneg_right
    (Frozen.error hg hf hp hν hγ (le_refl 1) (by positivity)
      (hc.cubic hr hu) hA hL hd) (hf.nonneg w)
  have ht : ‖x-w‖*(A*r/‖x-w‖) ≤ Q*r := by
    rw [mul_div_cancel₀ _ hd'.ne']
    exact mul_le_mul_of_nonneg_right haq hr.le
  have hw : 0 ≤ f w*‖x-w‖^γ := mul_nonneg (hf.nonneg _) (by positivity)
  have hj := reserved hg hf hp hshift hpro hQ one_pos
    (by positivity) ht le_rfl hw (.inl rfl)
  rw [zero_mul,add_zero] at hj
  have hk := shift_scale hr hd' ha hQ hν (hf.nonneg w) hpro (zero_le_one.trans hg.size) γ
  linarith only [hi,mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hr.le ν₀),hk]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
