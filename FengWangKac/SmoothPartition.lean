import FengWangKac.Macroscopic
import FengWangKac.Conservation

/-!
# Smooth partition for the localization in Section 5.3

The two functions are nonnegative and their squares sum to one. The collision
bound already includes the factor 1/N in the definition of the collision form.
-/

noncomputable section
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ}

structure SmoothPartition (f : Velocity → ℝ) (δ C : ℝ)
    (ρ₀ ρ₁ : Configuration N → ℝ) : Prop where
  smooth₀ : ContDiff ℝ ∞ ρ₀
  smooth₁ : ContDiff ℝ ∞ ρ₁
  nonneg₀ : ∀ V, 0 ≤ ρ₀ V
  nonneg₁ : ∀ V, 0 ≤ ρ₁ V
  square_sum : ∀ V, ρ₀ V ^ 2 + ρ₁ V ^ 2 = 1
  support₀ : Function.support ρ₀ ⊆ goodConfigurations f δ N
  support₁ : Function.support ρ₁ ⊆ badConfigurations f δ N
  collision : ∀ V, collisionForm V (fun i => particleGradient ρ₀ i V) +
    collisionForm V (fun i => particleGradient ρ₁ i V) ≤ C / N

end FengWangKac
