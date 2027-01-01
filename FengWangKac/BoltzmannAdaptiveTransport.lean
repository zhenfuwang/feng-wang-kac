import FengWangKac.BoltzmannAdaptiveWiden

/-! # Simultaneous lower and upper bounds at a moving peak -/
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

/-- Here N is one plus the terminal pressure at the fixed center.
The observation width Q may depend on N. -/
structure Transport (κ ν₀ K B ε L N Q Y : ℝ) : Prop where
  width : 4096 ≤ Q
  scale : N = 32*B*Y
  floor : 1 ≤ Y
  shift : Q^(saving ν₀) = N^2
  move : factor κ K (saving ν₀/4)*(K/ε*Q)^(saving ν₀/4) ≤ Y
  radius : factor κ K 1*L ≤ Y

theorem Transport.pressures (h : Transport κ ν₀ K B ε L N Q Y)
    (hm : Growth f κ K r) (hr : 0 < r) (hk : 0 < κ) (hu : κ ≤ 3)
    (hν : 0 < ν₀) (hL : 0 < L) (hB : 1 ≤ B) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hx : ‖x-y‖ ≤ (K/ε*Q)*r)
    (h₁ : N ≤ B*(1+pressure f r κ y)) (h₂ : 1+pressure f r κ y ≤ B*N) :
    Y ≤ pressure f (L*r) κ x ∧ Q^(-saving ν₀)*pressure f r κ x ≤ 1 := by
  have hq := h.width
  have hQ : 0 < Q := by linarith
  have hR : 1 ≤ K/ε*Q := one_le_mul_of_one_le_of_one_le
    ((one_le_div hε.1).mpr (hε.2.trans hm.bound)) (by linarith)
  have hα := div_pos (saving_pos hν) (by norm_num : (0:ℝ) < 4)
  have h₃ : (2:ℝ)^κ ≤ 8 := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq (by norm_num)
  have px := pressure_nn hm.density r κ x
  have py := pressure_nn hm.density r κ y
  have h₄ := (hm.spatial hk hα hr hR le_rfl hx).trans
    (add_le_add (mul_le_mul_of_nonneg_right h₃ py) h.move)
  rw [norm_sub_rev] at hx
  have h₅ := (hm.spatial hk hα hr hR le_rfl hx).trans
    (add_le_add (mul_le_mul_of_nonneg_right h₃ px) h.move)
  have h₆ := hm.radius hk one_pos hr (mul_pos hL hr) x
  rw [mul_div_cancel_right₀ _ hr.ne',Real.rpow_one] at h₆
  have hB' := zero_lt_one.trans_le hB
  have hY := h.floor
  have h₇ : 32*Y ≤ 1 + pressure f r κ y := by
    rw [h.scale] at h₁
    apply le_of_mul_le_mul_left _ hB'
    linarith only [h₁]
  constructor
  · linarith only [h₅,h₆,h₇,h.radius,hY]
  have h₈ : 32*B ≤ N := h.scale ▸ le_mul_of_one_le_right (by positivity) hY
  have h₉ : Y ≤ N := h.scale ▸ le_mul_of_one_le_left (by linarith) (by linarith)
  have hN : 0 < N := by linarith
  rw [Real.rpow_neg hQ.le,h.shift,inv_mul_le_iff₀ (by positivity),mul_one]
  linarith only [h₄,h₂,h₉,mul_le_mul_of_nonneg_right
    (show 8*B+1 ≤ N by linarith) hN.le]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
