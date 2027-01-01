import FengWangKac.BoltzmannCriticalBandMotion

/-! # Transferring the pressure discount to the observed spatial center -/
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

def damping (c ε K Q : ℝ) := c*(ε/K)^2/(2*Q)^3

theorem transfer (hf : Density f) (hk : 0 < κ) (hu : κ ≤ 3) (hL : 0 < L)
    (hr : 0 < r) (hQ : 1 ≤ Q) (ha : L ≤ Q) (hn : 3 ≤ n)
    (hc : 0 < c) (he : 0 < ε) (hK : 0 < K) (hz : ε/K ≤ shade n (Q*r) y x) :
    damping c ε K Q * pressure f r κ y ≤
      shade n (Q*r) y x * (c * pressure f (L*r) κ x) := by
  have hq := zero_lt_one.trans_le hQ
  have h := displaced hf hk hu hr (mul_pos hL hr) hQ
    (mul_le_mul_of_nonneg_right ha hr.le) hn x y
  have hs := shade_pos (mul_pos hq hr) n x y
  rw [damping,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hz 2) hc.le) (pressure_nn hf _ _ _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hs.le hc.le)]

theorem damping_at_peak (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (hu : κ ≤ 3) (he : κ = -(γ+ν₀))
    (hm : Mass f κ K) (hw : BalanceTail.Decay f P X)
    (hp : (κ-3)*(1-P) = κ) (hc : Choice l D ν₀ G P X ε δ J ξ) (hε : 0 < ε)
    (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n) (h : Scales G (C*K) K ν₀ J ξ A L Q c)
    (hr : 0 < r) (hx : Peak n (Q*r) r y f x)
    (hz : ε*r^κ ≤ maximum n (Q*r) r y f)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * (shade n (Q*r) y x * CapMass.motion b γ f x r) +
      damping c ε K Q * pressure f r κ y * r^κ ≤
      (nearCharge γ G H L K + c*K)*r^κ := by
  have hQ : 1 ≤ Q := by linarith [h.large,h.far,h.focus]
  have ha := mul_pos (zero_lt_one.trans_le hQ) hr
  have hz' := shade_pos ha n x y
  rw [hx.eq] at hz
  have h₁ := hz.trans (focused_le hm.density ha n r x y)
  have h₂ : ε/K ≤ shade n (Q*r) y x := by
    rw [div_le_iff₀ hm.pos]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr κ)
    rw [mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left (hm.cap hr x) hz'.le)
  have hl : 0 < L := by linarith [h.large,h.far]
  have h₃ := transfer hm.density hk hu hl hr hQ (by linarith [h.focus]) hn
    h.discount hε hm.pos h₂
  have h₄ := motion hb hg hγ hk he hm hw hp hc hs h₀ h hr hx h₁ hi
  have h₅ := nearCharge_nn hγ hg.size H L K
  have h₆ := mul_pos h.discount hm.pos
  refine le_trans ?_ (mul_le_of_le_one_left
    (show 0 ≤ (nearCharge γ G H L K + c*K)*r^κ by positivity) (shade_le ha n x y))
  linarith only [mul_le_mul_of_nonneg_left h₄ hz'.le,
    mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hr.le κ)]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
