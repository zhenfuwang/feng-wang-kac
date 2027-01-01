import FengWangKac.BoltzmannUniformCrossingSlice
import FengWangKac.BoltzmannWeightedDissScheme

/-! # Weighted Fisher bounds on a full interval of kinetic exponents -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

open Fisher Fisher.PowerWeight
open Fisher.Weighted (radialPrice reduced reduced_soft)

theorem info_order (hf : LogSlice f c C a A L) (h : i ≤ j) : info i f ≤ info j f := by
  refine mul_le_mul_of_nonneg_left (integral_mono (weighted_energy_int i hf)
    (weighted_energy_int j hf) ?_) (by norm_num)
  intro v
  simp only [weight_bracket]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) (by omega)) (sq_nonneg _)

theorem information_le (hf : LogSlice f c C a A L) (i : ℕ) :
    information f ≤ info i f := by
  refine mul_le_mul_of_nonneg_left (integral_mono (amplitude_energy_int hf)
    (weighted_energy_int i hf) ?_) (by norm_num)
  intro v
  simp only [weight_bracket]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (bracket_ge_one v))

theorem price_le (b : Angular) (i : ℕ) (h₀ : VerySoft γ₀) (hγ : VerySoft γ) (he : γ₀ ≤ γ) :
    PowerWeight.price i b γ ≤ PowerWeight.price i b γ₀ := by
  have hr : radialPrice γ ≤ radialPrice γ₀ := by
    have h := radial_mono (reduced_soft h₀) (reduced_soft hγ) (by unfold reduced; linarith)
    exact add_le_add (add_le_add le_rfl h) le_rfl
  have := factor_pos i
  have := b.second_pos
  have := angleMoment_nonneg b 1
  unfold PowerWeight.price
  gcongr

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
