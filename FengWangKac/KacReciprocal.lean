import FengWangKac.KacRoundTimeRate

/-!
# A bounded convex function for particle uniqueness

The derivative has a fixed sign. Its square divided by the second
derivative stays bounded on the entire nonnegative half line.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ}

def reciprocal (x : ℝ) := (1+x)⁻¹ - 1

def reciprocalSlope (x : ℝ) := -((1+x)⁻¹ ^ 2)

def localReciprocal (χ F : Configuration N → ℝ) : ℝ :=
  ∫ V, χ V * reciprocal (F V)

def roundReciprocalRate (χ : Configuration N → ℝ) (n : ℕ) (F : Configuration N → ℝ) : ℝ :=
  -(∫ V, χ V * reciprocalSlope (roundMollify n F V) * roundMollifiedRate n F V) / N

end FengWangKac
