import FengWangKac.ShortPairBasic
import FengWangKac.ShortTailBranch

/-!
# Time variables for the middle part of the short-time comparison

The first time variable belongs to the particle law, the second to the
one-particle logarithmic test. We keep the heat time fixed throughout.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortMiddle

variable {N : ℕ}

def TimeTest (L : ℝ) (u : ℝ → Velocity → ℝ) (F : ℝ → Configuration N → ℝ) (s c B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 (3*s),
    let D := ShortTail.branch L (F t)
    let A := fun θ => ∫ V, ShortPair.test (u θ) s V * D V
    ContinuousOn A (Icc s (2*s)) ∧ ∀ θ ∈ Ioo s (2*s), ∃ d, HasDerivAt A d θ ∧
      c * (∑ i, ∫ V, ShortPair.budget (u θ) s (V i) * D V) -
        B * N * exp (-2 * (N:ℝ)) * (1 + 1/s) ≤ d

end FengWangKac.ShortMiddle
