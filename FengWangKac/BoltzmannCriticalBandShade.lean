import FengWangKac.BoltzmannCriticalBandShift

/-! # Controlling the pressure at a displaced maximum by its spatial weight -/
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

theorem offset (hr : 0 < r) (hQ : 1 ≤ Q) (hn : 3 ≤ n) (hu : κ ≤ 3) (x y : Velocity) :
    shade n (Q*r) y x * (Q+‖x-y‖/r)^κ ≤ (2*Q)^3 := by
  have hq := zero_lt_one.trans_le hQ
  have ha := mul_pos hq hr
  have h₁ := shade_decay ha (by norm_num : 1 ≤ 1) x y
  have h₂ := mul_le_mul_of_nonneg_right (shade_le ha 1 x y) hq.le
  have h₃ : shade 1 (Q*r) y x * (Q+‖x-y‖/r) ≤ 2*Q := by
    rw [mul_add, ← mul_div_assoc]
    linarith only [h₂,(div_le_iff₀ hr).mpr h₁]
  have h₄ : 1 ≤ Q+‖x-y‖/r := le_add_of_le_of_nonneg hQ (by positivity)
  have h₅ : shade n (Q*r) y x ≤ (shade 1 (Q*r) y x)^3 := by
    simpa only [shade,pow_one] using
      pow_le_pow_of_le_one (shade_pos ha 1 x y).le (shade_le ha 1 x y) hn
  have h₆ : (Q+‖x-y‖/r)^κ ≤ (Q+‖x-y‖/r)^3 := by
    rw [← Real.rpow_natCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le h₄ hu
  refine (mul_le_mul h₅ h₆ (by positivity) (pow_nonneg (shade_pos ha _ _ _).le _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (shade_pos ha _ _ _).le (by positivity)) h₃ _

theorem displaced (hf : Density f) (hk : 0 < κ) (hu : κ ≤ 3)
    (hr : 0 < r) (hs : 0 < s) (hQ : 1 ≤ Q) (ha : s ≤ Q*r)
    (hn : 3 ≤ n) (x y : Velocity) :
    shade n (Q*r) y x * pressure f r κ y ≤ (2*Q)^3 * pressure f s κ x := by
  refine (mul_le_mul_of_nonneg_left (shift hf hk hr hs hQ ha x y)
    (shade_pos (mul_pos (zero_lt_one.trans_le hQ) hr) n x y).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (offset hr hQ hn hu x y) (pressure_nn hf _ _ _)

theorem shade_swap (n : ℕ) (a : ℝ) (x y : Velocity) :
    shade n a y x = shade n a x y := by rw [shade,shade,square,square,norm_sub_rev x y]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
