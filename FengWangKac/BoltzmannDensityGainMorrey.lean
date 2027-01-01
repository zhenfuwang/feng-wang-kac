import FengWangKac.BoltzmannDensityGainPower
import FengWangKac.BoltzmannUniformScoreJoint

/-! # Ball mass control for polynomially weighted square roots -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace DensityGain
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open Fisher.LocalCap.Nested.Endpoint.Polynomial
variable {ξ : Velocity} {j₀ : ℕ} {g₀ : ℝ → ℝ} {g₁ : ℕ → Velocity → ℝ}
variable {p₁ p₂ Z₁ W₃ : ℝ}
open Fisher.PowerWeight PolynomialLimit WeightedEndpoint
variable (j₀ : ℕ)

def order := 2*(2*j₀+1+1)

theorem square (hf : PositiveDensity f) (v : Velocity) :
    root j₀ f v ^ 2 = Relaxation.weight (order j₀) f v := by
  rw [← sq_abs,← Real.norm_eq_abs,root_square j₀ hf,weight_bracket]
  rfl

theorem mass_of_kernel (hf : PositiveDensity f) (hν : 0 < ν₀)
    (hi : Integrable (Relaxation.weight (order j₀) f))
    (ha : ∀ x, Expected volume (potential (order j₀) f x (2+ν₀)) H) :
    Mass (root j₀ f) ν₀ H := by
  intro r hr x
  have he : (fun v => root j₀ f v ^ 2) = Relaxation.weight (order j₀) f :=
    funext (square j₀ hf)
  rw [he]
  let F := Relaxation.weight (order j₀) f
  have hp (v) : 0 ≤ F v := by rw [show F v = _ from (square j₀ hf v).symm]; positivity
  have hh : ∀ᵐ v ∂volume, v ≠ x := by
    rw [ae_iff]
    simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha x).2 (by positivity : 0 ≤ r^(2+ν₀)))
  rw [← integral_const_mul]
  refine integral_mono_ae (hi.indicator measurableSet_closedBall)
    ((ha x).integrable.const_mul _) ?_
  filter_upwards [hh] with v hv
  change (closedBall x r).indicator F v ≤ r^(2+ν₀)*(F v*‖v-x‖^(-(2+ν₀)))
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have h := hp v
  by_cases hx : v ∈ closedBall x r
  · rw [indicator_of_mem hx,Real.rpow_neg hn.le,← mul_assoc,← div_eq_mul_inv,
      le_div_iff₀ (by positivity),mul_comm (r^(2+ν₀))]
    rw [mem_closedBall,dist_eq_norm] at hx
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le hx (by positivity)) h
  rw [indicator_of_notMem hx]
  positivity

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
