import FengWangKac.SharpSquareExample
import FengWangKac.SharpSquareFailure
import FengWangKac.SharpOptimalLocal

/-!
# Sharp entropy rates and exponential likelihood growth for the same data

The Gaussian with diagonal covariance (5/2, 1/4, 1/4) has both properties.
The reference equation is taken in the continuity class used for the
original estimates. No large-time estimate on the reference is assumed.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}

theorem sharpness_and_growth (h₀ : u 0 = datum)
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hc : ContinuousLandauC0 u) (hl : ContinuousLandauL1 u)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) :
    (∀ T : ℝ, 0 < T → OptimalLocalRates T u) ∧ Growth u ∧ Failure u := by
  have ha : Lower.Anisotropic exponent (u 0) := h₀.symm ▸ anisotropic
  have hv : 2 < directional (u 0) (axis 0) := by rw [h₀]; exact high
  obtain ⟨a,hi⟩ := ha.initial
  exact ⟨fun _ hT => optimal_local_rates_of_continuity ha hp hc hl hs he hT,
    growth_of_continuity hi (norm_axis 0) hv hp hc hl hs he,
    no_uniform_square hi (norm_axis 0) hv hp hc hl hs he⟩

end FengWangKac.Sharp.Square
