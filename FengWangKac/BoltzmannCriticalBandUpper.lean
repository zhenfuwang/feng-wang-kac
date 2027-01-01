import FengWangKac.BoltzmannCriticalBandLower

/-! # Upper variation at an arbitrary peak without a lower mass threshold -/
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

theorem unreserved (hg : Charges b ν₀ G) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hf : Density f) (hr : 0 < r)
    (hc : Allowance (CapMass.cap r) f x r A Q (H*r^κ) (K*r^κ) (K*r^κ))
    (hA : 2 ≤ A) (hL : 16*A ≤ L) (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ (CapMass.cap r) f x w) ≤
      fee G A L Q H K K ν₀ * r^κ * (‖x-w‖^(γ+ν₀)*f w) := by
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
  have hw : 0 ≤ f w*‖x-w‖^γ := mul_nonneg (hf.nonneg _) (by positivity)
  have hj := reserved hg hf hp hc.shifts hc.price hq' one_pos
    (by positivity) ht le_rfl hw (.inl rfl)
  rw [zero_mul,add_zero] at hj
  have hk := shift_scale hr hd' ha hq' hν (hf.nonneg w) hc.price (zero_le_one.trans hg.size) γ
  unfold fee
  linarith only [hi,mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hr.le ν₀),hk]

open CapMass

theorem upper_far (hg : Charges b ν₀ G) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hm : Mass f κ K) (hs : Slope n C)
    (hr : 0 < r) (hQ : 512 ≤ Q) (hx : Peak n (Q*r) r y f x)
    (hi : Integrable (test f x r) (full b γ).law) :
    r^ν₀ * CapMass.drift b γ f x r (localPairs x 32 r)ᶜ ≤
      fee G 2 32 Q (C*K) K K ν₀ * r^κ * pressure f r κ x := by
  have hf := hm.density
  have h₁ := potential_int hf (show 0 < 32*r by positivity) (show γ+ν₀ ≤ 0 by linarith) x
  have h₂ := outer_int hi
  have h₃ := (hm.watch hr x Q).allowance (A := 2) hf hr le_rfl le_rfl (by linarith) hx hs
  rw [← mul_assoc C] at h₃
  have h₄ : 0 ≤ fee G 2 32 Q (C*K) K K ν₀ * r^κ := by
    convert h₃.fee_nonneg hg.size le_rfl (by norm_num : (16:ℝ)*2 ≤ 32) ν₀ using 1
    unfold fee
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exterior hf hk hr (by linarith : r ≤ 32*r) x).le h₄)
  rw [far_eq hi 32]
  unfold test
  rw [Frozen.outer_eq hi, ← outer_eq he,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (h₂.integrableOn.const_mul _) (h₁.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hd
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hd
  exact unreserved hg hν hγ hf hr h₃ le_rfl (by norm_num) hd.le

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
