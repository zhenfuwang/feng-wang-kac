import FengWangKac.BoltzmannRightPeakAngular

/-! # The local price of a decrement of the exponential probe -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

open Backward

def Split (A δ ε k : ℝ) :=
  ∀ z F G : ℝ, 0 < z → 0 < G → G ≤ F →
    (F-G)*z^δ ≤ ε*z^A*F ∨ z^2*(F+G) ≤ k*(F-G)

theorem Split.drop (h : Split A δ ε k) (he : 0 < ε) (hk : 0 < k) (hr : 0 < r)
    (hd : 0 < δ) (hs : 0 ≤ s) (hg : 0 < G) (hgf : G ≤ F) (ht : 0 ≤ W)
    (hp : P ≤ 1) (hb : P ≤ (r⁻¹*s)^δ*W) :
    (F-G)*P ≤ k*r^2*((1/s)^2*((F-G)^2/(F+G))) + ε*((r⁻¹*s)^A * W * F) := by
  have hf := hg.trans_le hgf
  have hn := sub_nonneg.mpr hgf
  have hc : 0 ≤ (r⁻¹*s)^A := by positivity
  rcases eq_or_lt_of_le hs with h₀ | h₀
  · rw [← h₀,mul_zero,zero_rpow hd.ne',zero_mul] at hb
    exact (mul_nonpos_of_nonneg_of_nonpos hn hb).trans (by positivity)
  have hz : 0 < r⁻¹*s := by positivity
  rcases h _ _ _ hz hg hgf with h₁ | h₂
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ (F-G)*((r⁻¹*s)^δ*W) := mul_le_mul_of_nonneg_left hb hn
      _ = (F-G)*(r⁻¹*s)^δ*W := by ring
      _ ≤ ε*(r⁻¹*s)^A*F*W := mul_le_mul_of_nonneg_right h₁ ht
      _ = _ := by ring
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  refine (mul_le_of_le_one_right hn hp).trans ?_
  have hx := mul_le_mul_of_nonneg_right h₂ hn
  field_simp at hx ⊢
  nlinarith only [hx]

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
