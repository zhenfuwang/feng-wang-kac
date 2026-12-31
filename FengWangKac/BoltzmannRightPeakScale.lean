import FengWangKac.BoltzmannRightPeakFlux
import FengWangKac.BoltzmannRightPeakRadial

/-! # Choosing the inverse-distance scale from an essential height bound -/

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

def BallBound (f : Velocity → ℝ) (r X C α : ℝ) :=
  ∀ w : Velocity, ∀ R > (0:ℝ), (∫ v in closedBall w R, f v) ≤ C*X*R^2*(max 1 (R/r))^α

def amplify (a θ Z : ℝ) := 1+(a*Z)^θ

theorem amplify_nn (ha : 0 < a) (hZ : 0 < Z) (θ : ℝ) : 0 ≤ amplify a θ Z := by
  unfold amplify
  positivity

theorem frequency (hf : Density f) (hr : 0 < r) (hX : X ∈ Ioc (0:ℝ) 1) (hq : q ≤ 1)
    (hC : π*4/3 ≤ C) (ha : 0 ≤ α) (ha' : α < θ) (ht : θ < 1)
    (he : γ+δ = -(2+θ)) (h : BallBound f r (X^q) C α)
    (hZ : 0 < Z) (hh : ∀ᵐ v ∂volume, f v ≤ Z) :
    Frequency γ δ f (spatial C α θ * X^q * r^(-θ) * amplify (r/X) θ Z) := by
  have hx := hX.1
  let Y := max 1 (r/X*Z)
  have hy : 0 < Y := one_pos.trans_le (le_max_left _ _)
  have hl : r/Y ≤ r := div_le_self hr.le (le_max_left _ _)
  have hq' : X ≤ X^q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hX.2 hq
  have hm : Z ≤ X^q/(r/Y) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hq' (by positivity))
    rw [le_div_iff₀ (by positivity : 0 < r/Y),← mul_div_assoc,div_le_iff₀ hy,mul_comm X]
    have hh' : r/X*Z ≤ Y := le_max_right _ _
    rw [div_mul_eq_mul_div,div_le_iff₀ hx,mul_comm r] at hh'
    exact hh'
  intro w
  simp_rw [he]
  refine (velocity hf (div_pos hr hy) hl (Real.rpow_pos_of_pos hx q)
    hC ha ha' ht (h w) (hh.mono fun _ hv => hv.trans hm)).trans ?_
  have hc := spatial_pos (lt_of_lt_of_le (by positivity : 0 < π*4/3) hC) ha' ht
  rw [Real.div_rpow hr.le hy.le,Real.rpow_neg hy.le,div_inv_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Y amplify
  rw [Real.rpow_max zero_le_one (by positivity) (ha.trans ha'.le),Real.one_rpow]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
