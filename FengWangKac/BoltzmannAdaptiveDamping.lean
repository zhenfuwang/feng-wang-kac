import FengWangKac.BoltzmannAdaptiveGood

/-! # Dissipation at a peak under a single tail bound -/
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

theorem Growth.truncate (hm : Growth f κ K r) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    pressure f r κ x ≤ K + ∫ v, CapMass.outer f x κ r v := by
  rw [pressure_eq hm.density hk hr]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_right (hm.ball r le_rfl x)
    (by positivity)) ?_) le_rfl
  rw [mul_assoc,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one]

open CapMass

theorem good_motion (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hm : Growth f κ K r) (hw : Good f κ P X δ r)
    (hc : Choice l D ν₀ G P X ε δ J ξ)
    (hs : Slope n C) (h₀ : Tilt n H) (h : Scales G (C*K) K ν₀ J ξ A L Q c)
    (hr : 0 < r) (hx : Peak n (Q*r) r y f x)
    (hz : ε*r^κ ≤ sample (CapMass.cap r) f x)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * CapMass.motion b γ f x r + c * pressure f (L*r) κ x * r^κ ≤
      (nearCharge γ G H L K + c*K)*r^κ := by
  have hL : 4 ≤ L := by linarith [h.large,h.far]
  have hl : 0 < L := by linarith
  have hn := (hm.watch hr x Q).near hi hm.density hg hγ h₀ hr hL le_rfl h.focus hx
  have hg' := good_far hb hg hγ hk he hm hw hc hs h hr hx hz hi
  have hm' : r^ν₀*r^γ*r^κ = 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,show ν₀+γ+κ = 0 by linarith,Real.rpow_zero]
  have ht := mul_le_mul_of_nonneg_left ((hm.above (le_mul_of_one_le_left hr.le (by linarith : 1 ≤ L))).truncate hk (mul_pos hl hr) x)
    (mul_nonneg h.discount.le (Real.rpow_nonneg hr.le κ))
  have hn' : r^ν₀ * CapMass.drift b γ f x r (localPairs x L r) ≤
      nearCharge γ G H L K*r^κ := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (Real.rpow_nonneg hr.le _)).trans_eq ?_
    calc
      _ = nearCharge γ G H L K*r^κ*(r^ν₀*r^γ*r^κ) := by unfold nearCharge; ring
      _ = _ := by rw [hm',mul_one]
  rw [split_motion hi L,mul_add]
  linarith only [hg',ht,hn']

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
