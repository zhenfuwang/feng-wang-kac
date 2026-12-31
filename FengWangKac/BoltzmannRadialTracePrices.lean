import FengWangKac.BoltzmannRadialTraceShellEnergy
import FengWangKac.BoltzmannRadialTraceExcess

/-! # The coefficients of the Fisher and radial contributions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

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
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

def errorPrice (b : Angular) (A ε : ℝ) (n : ℕ) :=
  Radial.weight ε * turnPrice b A / n

def defectPrice (A ε l D : ℝ) (n : ℕ) :=
  Radial.weight ε * n * (3*angularPrice A l D)

theorem error_nn (he : 0 < ε) (b : Angular) (A : ℝ) (n : ℕ) :
    0 ≤ errorPrice b A ε n :=
  div_nonneg (mul_nonneg (Radial.weight_pos he).le (turn_nn _ _)) (by positivity)

theorem defect_nn (hb : PowerAngles b β ν₀ (π/2) l D) (he : 0 < ε) (A : ℝ) (n : ℕ) :
    0 ≤ defectPrice A ε l D n :=
  mul_nonneg (mul_nonneg (Radial.weight_pos he).le (by positivity))
    (mul_nonneg (by norm_num) (angularPrice_nn hb _))

theorem price_one (hs : 0 < s) (hR : s ≤ R)
    (he : 0 < ε) (hn : 0 < n) (b : Angular) (A : ℝ) :
    s^(-2:ℝ) * Radial.weight ε * n * (turnPrice b A*((n:ℝ)⁻¹)^2*s) ≤
    errorPrice b A ε n * R^2 * s^(-3:ℝ) := by
  refine le_trans (b := errorPrice b A ε n * s^2 * s^(-3:ℝ)) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le hR 2) (error_nn he _ _ _)) (by positivity))
  rw [errorPrice,rpow_neg hs.le,rpow_neg hs.le,rpow_two,rpow_ofNat]
  field_simp

theorem price_two (hs : 0 < s) (hR : s ≤ R)
    (he : 0 < ε) (n : ℕ) (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (A : ℝ) :
    s^(-2:ℝ) * Radial.weight ε * n * (3*(s^2 * angularPrice A l D)) ≤
    defectPrice A ε l D n * R^(-γ) * s^γ := by
  refine le_trans (b := defectPrice A ε l D n * s^(-γ) * s^γ) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.le hR (by linarith [hγ.2])) (defect_nn hb he _ _)) (by positivity))
  rw [defectPrice,rpow_neg hs.le,rpow_two,rpow_neg hs.le]
  have hp : 0 < s^γ := by positivity
  field_simp

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
