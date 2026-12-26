import FengWangKac.FiniteMomentComparison
import FengWangKac.FiniteMomentRadial

/-!
# Finite-horizon Gaussian envelope from boundedness and a moment

The initial Gaussian parameters are unchanged. The prefactor may grow
exponentially in time, with rate depending only on the initial parameters,
the uniform density bound and the moment bound. No normalization of the
positive-time slices or pointwise decay at infinity is required.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

/-- The coefficient estimate for the comparison needs only order four. -/
theorem finite_gaussian_upper_of_order {K M : ℝ} {n : ℕ} (a : InitialBounds)
    (hK : 0 < K) (hM : 0 < M) (hn : 4 ≤ n) :
    ∃ B > (0 : ℝ), ∃ β > (0 : ℝ), ∃ r > (0 : ℝ), ∀ f σ, InitialDensity a (f 0) →
      IsClassicalLandauSolution f σ → (∀ t, 0 ≤ t → ∀ v, f t v ≤ K) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ n * f t v)) →
      (∀ t, 0 ≤ t → (∫ v, bracket v ^ n * f t v) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, f t v ≤ B * exp (r * t) * exp (-β * ‖v‖ ^ 2) := by
  let β := 1 / a.L₀
  have hβ : 0 < β := div_pos zero_lt_one a.gaussian_pos
  have hc := FiniteMoment.coefficient_pos hK hM
  refine ⟨a.L₀,a.gaussian_pos,β,hβ,4 * β ^ 2 * FiniteMoment.coefficient K M + 8 * π * K,
    by positivity,fun f σ hi h hu hj hm => ?_⟩
  refine FiniteMoment.comparison h hK hc a.gaussian_pos hβ hu ?_ ?_
  · intro v
    rw [show -β * ‖v‖ ^ 2 = -‖v‖ ^ 2 / a.L₀ by unfold β; ring]
    exact hi.gaussian v
  · intro t ht v
    exact FiniteMoment.radial_trace hK hn (h.nonneg t ht.le) (hu t ht.le) (hj t ht.le)
      (hm t ht.le) v _ (h.factor t ht v)

/-- Finite-horizon envelope at the moment order of the absolute gradient estimate. -/
theorem finite_gaussian_upper_of_moment {K M : ℝ} (a : InitialBounds)
    (hK : 0 < K) (hM : 0 < M) :
    ∃ B > (0 : ℝ), ∃ β > (0 : ℝ), ∃ r > (0 : ℝ), ∀ f σ, InitialDensity a (f 0) →
      IsClassicalLandauSolution f σ → (∀ t, 0 ≤ t → ∀ v, f t v ≤ K) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 44 * f t v)) →
      (∀ t, 0 ≤ t → (∫ v, bracket v ^ 44 * f t v) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, f t v ≤ B * exp (r * t) * exp (-β * ‖v‖ ^ 2) :=
  finite_gaussian_upper_of_order a hK hM (by decide : 4 ≤ 44)

end FengWangKac
