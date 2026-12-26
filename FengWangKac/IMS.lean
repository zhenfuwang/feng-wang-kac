import FengWangKac.IMSIdentity
import FengWangKac.IMSSmall
import FengWangKac.ProjectedDefect
import FengWangKac.DefectEstimate

/-!
# The small-velocity estimate and Proposition 3.5

The estimates on good and exceptional configurations, combined by the
IMS identities, give the small-velocity inequality. Together with the
large-velocity estimate this controls the full defect at every positive
radius, with constants uniform in the number of particles.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

/-- The small-velocity bound at the end of Section 5.3. -/
theorem small_velocity_estimate (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      Function.support F ⊆ lowEnergy K N → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F (absoluteScore f P)) → ∀ R : ℝ, 1 ≤ R →
      integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
        (1 / 2 : ℝ) * dissipation F P + A * R * (normalizedEntropy F (tensorDensity f) + 1 / N) :=
  ims_of_good G H K l L hK hl hL fun c hc =>
    good_defect_estimate G H K l L c hK hl hL hc (1 / 2) (by norm_num)

/-- Proposition 3.5 for weak relative scores and regular Gaussian profiles. -/
theorem ims_defect_estimate (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      Function.support F ⊆ lowEnergy K N → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F (absoluteScore f P)) → ∀ R : ℝ, 0 < R →
      integratedDefect f F ≤ dissipation F P +
        C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) + C * exp (-c * R ^ 2) := by
  obtain ⟨A,hA,hsmall⟩ := small_velocity_estimate G H K l L hK hl hL
  obtain ⟨C,c,hC,hc,h⟩ := defect_estimate G H K l L A hK.le hl hL hA.le
  refine ⟨C,c,hC,hc,fun {N} hN f F P hf hcont hb hF hs hp ha R hR => ?_⟩
  exact h hN f F P hf hcont.continuous (contDiff_logGradient hf.pos hcont)
    hb hF hs hp ha R hR (hsmall hN f F P hf hcont hb hF hs hp ha R)

end FengWangKac
