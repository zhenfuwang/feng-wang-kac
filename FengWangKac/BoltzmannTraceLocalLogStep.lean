import FengWangKac.BoltzmannTraceLocalLogCost

/-! # A cap estimate at four times a radius of low pressure -/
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
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

variable (p₀ : Plan κ ν₀)

theorem interior (hf : Density f) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hr : 0 < r)
    (h : Region f p₀.w κ p₀.μ p₀.μ ρ)
    (hcost : (count p₀ ρ+1)*ρ^(-1:ℝ) + 4 + (p₀.w.q+3)*ρ^(-1:ℝ) ≤ -Real.log r)
    (hB : Budget f r κ (ρ^(-p₀.μ))) (hy : bracket y ≤ ρ^(-p₀.μ)) :
    sample (CapMass.cap (4*r)) f y ≤ ρ^p₀.w.m*(4*r)^κ := by
  have hq : 0 ≤ p₀.w.q := by linarith [p₀.w.spread,p₀.w.split,p₀.w.aperture]
  have hρ' := hρ.1
  have hρ₀ : ρ ∈ Ioc (0:ℝ) 1 := ⟨hρ',by linarith [hρ.2]⟩
  have hc : 0 ≤ count p₀ ρ := by unfold count price; positivity
  obtain ⟨i,hi,hi'⟩ := steps_fit hr hρ₀ hq hc hcost
  have hR : 2 ≤ ρ^(-1:ℝ) := by
    rw [Real.rpow_neg_one,← one_div,le_div_iff₀ hρ']
    linarith [hρ.2]
  have hQ : 1 ≤ ρ^(-p₀.w.q) := (Real.rpow_zero ρ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hρ' hρ₀.2 (neg_nonpos.mpr hq))
  have h₁ := h.steps y hy
  refine (centered hf (mul_pos (zero_lt_one.trans_le hQ) (by positivity : 0 < 4*r))
    (by positivity) (by have := p₀.w.index; omega : 1 ≤ p₀.w.n) y).trans ?_
  by_contra! hz
  have hh := h₁.sum hf hk hu hR hQ p₀.w.index i hr hi' hB hz
  unfold count at hi
  exact ((div_lt_iff₀ (by positivity)).mp hi).not_ge
    (hh.trans (mul_le_mul_of_nonneg_left (softened_bound hf (by linarith) hr hB y)
      (by unfold price; positivity)))

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
