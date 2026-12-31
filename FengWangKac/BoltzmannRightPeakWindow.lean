import FengWangKac.BoltzmannRightPeakChoice
import FengWangKac.BoltzmannRightPeakInterpolation

/-! # The maximizing scale controls every ball throughout the comparison interval -/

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

theorem Almost.window (ha : Almost P₂ f u ρ s T t r X)
    (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hs : 0 ≤ s) (hρ : 0 < ρ) (ht : t ∈ Ico s T)
    (hr : 0 < r) (hx : 0 < X) (hτ : 2*(τ-t) ≤ T-t) (ξ₁ : Velocity) :
    Local u P₂ ξ₁ r X (localPrice f A P₂.q) t τ := by
  have hh (y) (hy : y ∈ Icc t τ) (R) (hR : 0 < R) (w) :
      massRatio f (u y) w R ≤ factor A * X * (max 1 (R/r))^P₂.p := by
    obtain ⟨hy',hd⟩ := duration_le P₂.pos ht.2
      (show 2*(y-t) ≤ T-t by linarith only [hy.2,hτ])
    exact RightPeak.compare P₂ hr hR hρ hx ht.2 hy' hd
      (ha y ⟨ht.1.trans hy.1,hy'⟩ R hR w)
  constructor
  · intro y hy w R hR
    have hy' := (hs.trans ht.1).trans hy.1
    exact interpolate P₂ (hf y hy') hR hx (ratio_bounds hl hy' hR w) (hh y hy R hR w)
  intro y hy
  have hv := hh y hy r hr ξ₁
  rw [div_self hr.ne',max_self,Real.one_rpow,mul_one] at hv
  have hc : unitSize f*factor A ≤ localPrice f A P₂.q :=
    (le_max_left _ _).trans (le_max_right _ _)
  rw [ratio_id f (u y) ξ₁ hr]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hv (unit_pos f).le).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hc hx.le))

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
