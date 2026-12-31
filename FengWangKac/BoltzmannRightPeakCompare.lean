import FengWangKac.BoltzmannRightPeakRatio

/-! # Scale comparison for the regularized supremum -/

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

def factor (A : ℝ) := 2*(2:ℝ)^(A⁻¹)

theorem factor_pos (A : ℝ) : 0 < factor A := by unfold factor; positivity

theorem scale_le (hr : 0 < r) (hρ : 0 < ρ) (hR : 0 < R) :
    max ρ R ≤ max ρ r * max 1 (R/r) := by
  refine max_le ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity)
    (le_max_left _ _))) ?_
  exact le_trans (le_of_eq (by field_simp : R = r*(R/r)))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity))

theorem compare (P₂ : Powers γ ν₀ A)
    (hr : 0 < r) (hR : 0 < R) (hρ : 0 < ρ) (hx : 0 < X)
    (ht : t < T) (hτ : τ < T)
    (hd : duration A T t ≤ (2:ℝ)^(A⁻¹)*duration A T τ)
    (h : ratio P₂ ρ T τ R Y ≤ 2*ratio P₂ ρ T t r X) :
    Y ≤ factor A * X * (max 1 (R/r))^P₂.p := by
  have hp := duration_pos ht A
  have hp' := duration_pos hτ A
  rw [ratio,ratio,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hs := Real.rpow_le_rpow (by positivity) (scale_le hr hρ hR) P₂.ppos.le
  rw [Real.mul_rpow (by positivity) (by positivity)] at hs
  have h' := h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hx.le) zero_le_two)
    hs (by positivity) (by positivity))
  apply (mul_le_mul_iff_right₀ hp').mp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (max ρ r)^P₂.p)).mp
  exact h'.trans_eq (by unfold factor; ring)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
