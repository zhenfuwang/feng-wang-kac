import FengWangKac.BoltzmannCriticalBandNet
import FengWangKac.BoltzmannHSEctContact

/-! # Scaling an angular discount against the collision frequency -/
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

theorem discount_scale (hr : 0 < r) (hd : 0 < d) (hJ : 0 < J) (γ ν₀ : ℝ) :
    r^ν₀*d^γ*(J*r/d)^(-ν₀) = J^(-ν₀)*d^(γ+ν₀) := by
  rw [Real.div_rpow (by positivity) hd.le,Real.mul_rpow hJ.le hr.le,
    Real.rpow_neg hr.le,Real.rpow_neg hd.le,Real.rpow_add hd]
  field_simp

theorem partner (hg : Charges b ν₀ G) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hf : Density f) (hr : 0 < r)
    (hc : Allowance (CapMass.cap r) f x r A Q (H*r^κ) (K*r^κ) (K*r^κ))
    (hj : 0 < J) (hJ : 2*J ≤ A) (hA : 2 ≤ A) (hL : 16*A ≤ L) (hd : L*r ≤ ‖x-w‖)
    (hnet : (∫ σ, ribbon b (incoming (x,w)) (J*r/‖x-w‖) σ *
      LocalMass.step (1+‖x‖) (CapMass.cap r) f x w σ ∂surface) ≤
      -((J*r/‖x-w‖)^(-ν₀)*(ξ*r^κ))) :
    r^ν₀ * (f w * unrestricted b γ (CapMass.cap r) f x w) ≤
      (fee G A L Q H K K ν₀ - J^(-ν₀)*ξ)*r^κ*(‖x-w‖^(γ+ν₀)*f w) := by
  have ha : 1 ≤ A := by linarith
  have hq := ha.trans hc.size
  have hq' := zero_lt_one.trans_le hq
  have hd' : 0 < ‖x-w‖ := (mul_pos (by linarith : 0 < L) hr).trans_le hd
  have hp := CapMass.probe_cap hr
  have hi := mul_le_mul_of_nonneg_right
    (error hg hf hp hν hγ (by norm_num : (1:ℝ) ≤ 128) hc.prox hq hc.center
      hc.near hc.all hA hL hd) (hf.nonneg w)
  have ht : ‖x-w‖*(A*r/‖x-w‖) ≤ Q*r := by
    rw [mul_div_cancel₀ _ hd'.ne']
    exact mul_le_mul_of_nonneg_right hc.size hr.le
  have ht' : 2*(J*r/‖x-w‖) ≤ A*r/‖x-w‖ := by
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ hr.le) hd'.le
  have hw : 0 ≤ f w*‖x-w‖^γ := mul_nonneg (hf.nonneg _) (by positivity)
  have hj' := reserved hg hf hp hc.shifts hc.price hq' (show 0 < J*r/‖x-w‖ by positivity)
    (by positivity) ht hw le_rfl (.inr ht')
  have hj'' := mul_le_mul_of_nonneg_left
    (hj'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnet hw)))
    (Real.rpow_nonneg hr.le ν₀)
  have hk := shift_scale hr hd' ha hq' hν (hf.nonneg w) hc.price (zero_le_one.trans hg.size) γ
  have he := congrArg (fun z => z*(f w*ξ*r^κ)) (discount_scale hr hd' hj γ ν₀)
  unfold fee
  linarith only [hi,hj'',hk,he]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
