import FengWangKac.LocalLandauEntropy
import FengWangKac.MomentGrowthEnergy
import FengWangKac.MaxwellianEntropy
import FengWangKac.PreliminaryMoment

/-!
# Uniform moments from local spatial estimates and entropy decay

The linear growth estimate uses a uniform bound on the density and mass
conservation. Quadratic entropy decay then compensates the growth of the
moment of twice the desired order. The constants do not depend on the
Gaussian envelopes chosen on individual compact time intervals.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

/-- The same linear moment bound holds for every solution with the given
initial data bounds and the given global density bound. -/
theorem linear_moment_of_local (a : InitialBounds) {K : ℝ} (hK : 0 < K)
    {k : ℕ} (hk : 4 ≤ k) :
    ∃ B > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ B * (1 + t) := by
  obtain ⟨B,hB,hb⟩ := linear_moment_of_mass a hK hk
  refine ⟨B,hB,fun u h hu => ?_⟩
  obtain ⟨σ,hσ⟩ := h.classical
  exact hb u σ h.initial hσ h.smooth (fun t ht => h.mass t ht.le) hu

/-- Lemma 2.1 (1) assuming quadratic relaxation of the relative entropy. -/
theorem uniform_moment_of_local_decay (a : InitialBounds) {K D : ℝ} (hK : 0 < K)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ M > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      (∀ t, 0 ≤ t → velocityEntropy (u t) maxwellian ≤ D / (1 + t)^2) →
      ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ M := by
  obtain ⟨B,_,hb⟩ := linear_moment_of_local a hK (show 4 ≤ 2 * k by omega)
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_relaxation k B D
  refine ⟨M,hM,fun u h hu hd t ht => ?_⟩
  obtain ⟨hi,he⟩ := hb u h hu t ht
  exact hm t ht (u t) (h.positiveDensity t ht) (h.entropy_integrable t ht) (hd t ht) hi he

end FengWangKac
