import FengWangKac.BoltzmannFarDecayMotion
import FengWangKac.BoltzmannCriticalBandFar

/-! # An upper bound on a single collision at a weighted cap maximum -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

theorem bound (hg : Charges b ν₀ G) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hf : Density f) (hp : Probe r ψ)
    (hc : Allowance ψ f x r A Q H E U)
    (hA : 2 ≤ A) (hL : 16*A ≤ L) (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ ψ f x w) ≤
      fee G A L Q H E U ν₀ * (‖x-w‖^(γ+ν₀)*f w) := by
  have ha : 1 ≤ A := by linarith
  have hq := ha.trans hc.size
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := (mul_pos (by linarith : 0 < L) hr).trans_le hd
  have hi := mul_le_mul_of_nonneg_right
    (error hg hf hp hν hγ (by norm_num : (1:ℝ) ≤ 128) hc.prox hq hc.center
      hc.near hc.all hA hL hd) (hf.nonneg w)
  have hj := reserved (γ := γ) (D := 0) hg hf hp hc.shifts hc.price
    (one_pos.trans_le hq) one_pos
    (show 0 < A*r/‖x-w‖ from div_pos (mul_pos (one_pos.trans_le ha) hr) hd') (by
      rw [mul_div_cancel₀ _ hd'.ne']; exact mul_le_mul_of_nonneg_right hc.size hr.le)
    le_rfl (mul_nonneg (hf.nonneg w) (by positivity)) (Or.inl rfl)
  rw [zero_mul,add_zero] at hj
  have hk := shift_scale hr hd' ha (one_pos.trans_le hq) hν (hf.nonneg w)
    hc.price (zero_le_one.trans hg.size) γ
  unfold fee
  linarith only [hi,mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hr.le ν₀),hk]

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
