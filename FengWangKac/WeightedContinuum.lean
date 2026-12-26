import FengWangKac.WeightedContinuumFisher
import FengWangKac.WeightedCovariance

/-!
# A weighted estimate with a constant uniform in time

Only the density ceiling enters the constant. The fourth moment
data and the pointwise score growth used to justify the integrals
are allowed to vary from one density to the next.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

open Continuum

theorem weighted_fisher_of_dissipation (K : ℝ) :
    ∃ C > (0 : ℝ), ∀ (f : Velocity → ℝ) (D : ℝ),
      PositiveDensity f → (∀ v, f v ≤ K) → (∫ v, ‖v‖^2 * f v) = 3 →
      Differentiable ℝ f → Data f (maxwellianScore f) D →
      Centered f (maxwellianScore f) →
      Integrable (fun v => bracket v ^ 5 * f v) →
      1 ≤ (∫ v, bracket v ^ 5 * f v) →
      Integrable (landauDissipationDensity f) →
      Integrable (fun w => ‖maxwellianScore f w‖ ^ 2 / bracket w ^ 3 * f w) →
      (∫ w, ‖maxwellianScore f w‖ ^ 2 / bracket w ^ 3 * f w) ≤
        C * (∫ v, bracket v ^ 5 * f v)^2 * landauEntropyDissipation f := by
  obtain ⟨c₁,h₁,hl⟩ := weighted_covariance_lower K
  obtain ⟨c₂,h₂,hx⟩ := weighted_cross_lower K
  let c := min c₁ c₂
  have hc : 0 < c := lt_min h₁ h₂
  refine ⟨(64*c^2+32) / c^4, by positivity, ?_⟩
  intro f D hf hk he hd h hz hi hm hI hW
  have hp := fun v => (h.pos v).le
  have ha := h.mixed_centered hd (logGradient_maxwellian_ratio hd hf.pos) hz.velocity
  refine h.weighted_fisher hz ha hi hI hW hf rfl hm hc ?_ ?_
  · intro T
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hl f h.density hp hf.mass he hk T)
  · intro x
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (hx f h.density hp hf.mass he hk x)

end FengWangKac
