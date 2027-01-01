import FengWangKac.BoltzmannAdaptiveWindow

/-! # Sufficient damping from one superlevel at a good time -/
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

/-- A single tail estimate at the level used for the collision band. -/
def Good (f : Velocity → ℝ) (κ P X δ r : ℝ) :=
  Superlevel.tail (δ*r^(κ-3)) f ≤ X*δ^(1-P)*r^κ

theorem net (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hw : Good f κ P X δ r)
    (hc : Choice l D ν₀ G P X ε δ J ξ)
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
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by positivity)))
    (mul_le_mul_of_nonneg_left hz (mul_nonneg (bandFloor_pos hb.lower_pos _).le
      (by positivity)))).trans ?_)
  have h := mul_le_mul_of_nonneg_left hc.gain (show 0 ≤ s^(-ν₀)*r^κ by positivity)
  linarith only [h]

open CapMass

theorem good_far (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hm : Growth f κ K r) (hw : Good f κ P X δ r)
    (hc : Choice l D ν₀ G P X ε δ J ξ)
    (hs : Slope n C) (h : Scales G (C*K) K ν₀ J ξ A L Q c)
    (hr : 0 < r) (hx : Peak n (Q*r) r y f x)
    (hz : ε*r^κ ≤ sample (CapMass.cap r) f x)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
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
  unfold CapMass.test
  rw [Frozen.outer_eq hi, ← outer_eq he,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (h₂.integrableOn.const_mul _) (h₁.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hd
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hd
  have hd' := (mul_pos hl hr).trans hd
  have hu : 2*(J*r/‖x-w‖) ≤ 1 := by
    rw [← mul_div_assoc,← mul_assoc,div_le_iff₀ hd',one_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith [h.cover] : 2*J ≤ L) hr.le).trans hd.le
  have hh := net hb hg hf hw hc hr hd' rfl hu hz
  exact (partner hg hb.exponent.1 hγ hf hr h₃ (zero_lt_one.trans_le hc.ratio)
    h.cover ha hL hd.le hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.absorb (by positivity))
      (mul_nonneg (by positivity) (hf.nonneg _)))

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
