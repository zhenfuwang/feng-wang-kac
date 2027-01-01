import FengWangKac.BoltzmannAdaptiveConfig

/-! # Uniform growth and strict inward motion on good times -/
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

theorem Config.rates (h : Config γ ν₀ κ l D G C H K B P ε d N Q)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3) (he : κ = -(γ+ν₀))
    (hm : Growth f κ K r) (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < d)
    (hB : 1 ≤ B) (hε : ε ∈ Ioc (0:ℝ) 1) (hs : Slope n C) (hH : Tilt n H) (hn : 1 ≤ n)
    (hx : Peak n (Q*r) r y f x) (hz : ε*r^κ ≤ maximum n (Q*r) r y f)
    (hi : Integrable (CapMass.test f x r) (full b γ).law)
    (h₁ : N ≤ B*(1+pressure f r κ y)) (h₂ : 1+pressure f r κ y ≤ B*N) :
    r^ν₀ * (shade n (Q*r) y x * CapMass.motion b γ f x r) ≤ cost γ ν₀ κ G H C*K^2*r^κ ∧
    (Good f κ P 1 (ε^(2:ℝ)) r →
      r^ν₀ * (shade n (Q*r) y x * CapMass.motion b γ f x r) ≤ -(4*K/d)*r^κ) := by
  obtain ⟨A,L,J,c,Y,hc,hsc,ht,hc'⟩ := h.data
  have hq := h.width
  have ha := mul_pos (show 0 < Q by linarith) hr
  have hL : 0 < L := by linarith [hsc.large,hsc.far]
  have hsh := shade_pos ha n x y
  obtain ⟨h₃,h₄,h₅⟩ := at_peak hm (by linarith : 1 ≤ Q) hr hε.1 hn hx hz
  obtain ⟨h₆,h₇⟩ := ht.pressures hm hr hk hu hb.exponent.1 hL hB hε h₄ h₁ h₂
  have h₈ := motion hg ⟨hb.exponent.1,hν⟩ hγ he hm hr hr' hu hq h₇ hx hs hH hi
  have h₉ := cost_pos hγ hb.exponent.1 hg.size hs.size H κ
  rw [mul_left_comm]
  constructor
  · exact (mul_le_mul_of_nonneg_left h₈ hsh.le).trans (mul_le_of_le_one_left
      (by positivity) (shade_le ha n x y))
  intro hw
  have hdamp := good_motion hb hg hγ hk he hm hw hc hs hH hsc hr hx h₅ hi
  have h₁₀ : r^ν₀ * CapMass.motion b γ f x r ≤ -(4*K/d*(K/ε))*r^κ := by
    linarith only [hdamp,mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hr.le κ),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ hsc.discount.le)
        (Real.rpow_nonneg hr.le κ)]
  have hK := hm.pos
  have hp := hε.1
  refine (mul_le_mul_of_nonneg_left h₁₀ hsh.le).trans
    ((mul_le_mul_of_nonpos_right h₃ (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))).trans_eq ?_)
  field_simp

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
