import FengWangKac.KacRoundErrorWeight

/-!
# The averaged squared commutator

Both factors of the particle count are retained, from the normalized
entropy and the normalization of the pair generator.
-/

noncomputable section
open Set

namespace FengWangKac

variable {N : ℕ}

def angularErrorSum (K L : Set (Configuration N)) (n : ℕ) (F : Configuration N → ℝ) :=
  K.indicator fun V => (∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, angularError L F i j k n V ^ 2) / N / N

theorem angularErrorSum_nonneg (K L : Set (Configuration N)) (n : ℕ)
    (F : Configuration N → ℝ) (V : Configuration N) : 0 ≤ angularErrorSum K L n F V := by
  unfold angularErrorSum
  by_cases h : V ∈ K
  · rw [indicator_of_mem h]
    positivity
  · rw [indicator_of_notMem h]

end FengWangKac
