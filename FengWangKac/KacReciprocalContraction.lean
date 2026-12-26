import FengWangKac.KacReciprocal
import FengWangKac.WeakLocalization

/-!
# The weighted contraction property for a bounded convex function
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

def ReciprocalContraction {N : ℕ} (F : ℝ → Configuration N → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) → ∀ r t, 0 ≤ r → r ≤ t →
      (∫ V, ψ (energy V) * reciprocal (F t V)) ≤ ∫ V, ψ (energy V) * reciprocal (F r V)

end FengWangKac
