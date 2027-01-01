import FengWangKac.BoltzmannRibbonPatchLoss
import FengWangKac.BoltzmannCriticalBandFar

/-! # Far-field pressure discount from a radius-local excess estimate -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

structure Wide (G H K ν₀ J ξ A L Q c : ℝ) : Prop extends
    CriticalBand.Scales G H K ν₀ J ξ A L Q c where
  wide : J^2 ≤ L

theorem wide_scales (hn : 0 < ν₀) (hj : 1 ≤ J) (hξ : 0 < ξ) (G H K : ℝ) :
    ∃ A L Q c, Wide G H K ν₀ J ξ A L Q c := by
  have hp := one_pos.trans_le hj
  have hx : 0 < J^(-ν₀)*ξ/(J^2)^(-ν₀) := by positivity
  obtain ⟨A,L,Q,c,h⟩ := CriticalBand.scales hn (show 0 < J^2 by positivity) hx G H K
  have hg := h.cover
  have hl := h.far
  refine ⟨A,L,Q,c,⟨⟨h.large,by nlinarith,h.far,h.focus,h.discount,?_⟩,by nlinarith⟩⟩
  have he := h.absorb
  rwa [mul_div_cancel₀ _ (by positivity : (J^2)^(-ν₀) ≠ 0)] at he

open CapMass

theorem far (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hm : Mass f κ K) (hw : Level f κ δ η J r)
    (hc : Margin l D ν₀ G ε δ η J ξ)
    (hs : Slope n C) (h : Wide G (C*K) K ν₀ J ξ A L Q c)
    (hr : 0 < r) (hx : Peak n (Q*r) r y f x)
    (hz : ε*r^κ ≤ sample (CapMass.cap r) f x)
    (hi : Integrable (test f x r) (full b γ).law) :
    r^ν₀ * CapMass.drift b γ f x r (localPairs x L r)ᶜ ≤
      (-c*r^κ)*(∫ w, outer f x κ (L*r) w) := by
  have ha := h.large
  have hL := h.far
  have hl : 0 < L := by linarith
  have hf := hm.density
  have h₁ := potential_int hf (mul_pos hl hr) (show γ+ν₀ ≤ 0 by linarith) x
  have h₂ := outer_int hi
  have h₃ := (hm.watch hr x Q).allowance (A := A) hf hr le_rfl ha (by linarith [h.focus]) hx hs
  rw [← mul_assoc C] at h₃
  rw [far_eq hi L]
  unfold test
  rw [Frozen.outer_eq hi, ← outer_eq he,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (h₂.integrableOn.const_mul _) (h₁.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hd
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hd
  have hd' := (mul_pos hl hr).trans hd
  have hu : 2*(J*r/‖x-w‖) ≤ 1 := by
    rw [← mul_div_assoc,← mul_assoc,div_le_iff₀ hd',one_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith [h.cover] : 2*J ≤ L) hr.le).trans hd.le
  have hh := loss hb hg hf hw hc hr hd'
    ((mul_le_mul_of_nonneg_right h.wide hr.le).trans hd.le) rfl hu hz
  exact (CriticalBand.partner hg hb.exponent.1 hγ hf hr h₃ (zero_lt_one.trans_le hc.ratio)
    h.cover ha hL hd.le hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.absorb (by positivity))
      (mul_nonneg (by positivity) (hf.nonneg _)))

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
