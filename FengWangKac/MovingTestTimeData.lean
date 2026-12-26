import FengWangKac.MovingTest

/-!
# Hypotheses for moving weak tests

All spatial derivatives and the frozen generator are used at positive
test times. At zero only continuity of the test itself is required.
The uniform bounds are local in the length of the time interval.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ}

def testTimeDerivative (φ : ℝ → Configuration N → ℝ) (t : ℝ) (V : Configuration N) : ℝ :=
  deriv (fun r => φ r V) t

/-- The time of the density is s, while the spatial test is frozen at u. -/
def frozenGeneratorRate (F φ : ℝ → Configuration N → ℝ) (s u : ℝ) : ℝ :=
  ∫ V, kacGenerator (φ u) V * F s V

structure MovingTestData (F φ : ℝ → Configuration N → ℝ) (K : ℝ) : Prop where
  smooth : ∀ t, 0 < t → ContDiff ℝ ∞ (φ t)
  smooth_rate : ∀ t, 0 < t → ContDiff ℝ ∞ (testTimeDerivative φ t)
  continuous_initial : Continuous (φ 0)
  continuous : ∀ V, ContinuousOn (fun t => φ t V) (Ici 0)
  differentiable : ∀ V t, 0 < t → DifferentiableAt ℝ (fun r => φ r V) t
  continuous_rate : ∀ V, ContinuousOn (fun t => testTimeDerivative φ t V) (Ioi 0)
  derivative_bound : ∀ T, 0 < T → ∃ B : ℝ, 0 ≤ B ∧
    ∀ t ∈ Ioc 0 T, ∀ V ∈ lowEnergy K N, |testTimeDerivative φ t V| ≤ B
  generator : ∀ T, 0 < T → ∃ b : ℝ → ℝ, IntervalIntegrable b volume 0 T ∧
    ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      ContinuousOn (frozenGeneratorRate F φ s) (Ioc 0 T) ∧
      (∀ u ∈ Ioc 0 T, |frozenGeneratorRate F φ s u| ≤ b s) ∧
      Integrable (fun V => kacGenerator (φ s) V * F s V)

end FengWangKac
