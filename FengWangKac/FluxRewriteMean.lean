import FengWangKac.FluxRewriteIntegrability
import FengWangKac.FluxRegularity
import FengWangKac.RenyiGaussian

/-!
# The defect rewrite for a Gaussian reference

The uniform Gaussian upper bound supplies both the moment envelope for
the mean flux and the regularity needed to use it in the weak score
identity. The singular pair integrals are obtained from the weak score
and the energy support.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {G H K l L : ℝ}
  {F : Configuration N → ℝ} {P : Configuration N → Configuration N}

theorem GaussianProfile.fluxWeight (hf : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L) :
    FluxWeight f (L * exp (l / 3) / (l / 3)) (2 * (l / 3)) := by
  apply FluxWeight.of_gaussian hf.integrable.aestronglyMeasurable hL.le (by positivity)
  filter_upwards [hf.upper] with v hv
  rw [Real.norm_of_nonneg (hf.pos v).le, show 3 * (l / 3) = l by ring]
  exact hv

namespace HasWeakRelativeScore

/-- Integrability for the entropy balance and the defect estimate. -/
theorem integrable_defect (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (h : FluxBounds f G H) (hJ : ContDiff ℝ 1 (meanFlux f)) :
    Integrable (fun V => meanFieldDefect f V * F V) := by
  simp only [meanFieldDefect, sub_mul, div_mul_eq_mul_div, sum_mul]
  apply Integrable.sub
  · apply Integrable.div_const
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j hj => ?_
    have hij := (mem_Ioi.mp hj).ne
    simp only [pairDefect, add_mul]
    exact (hp.integrable_directed hF hn hs h hij).add (hp.integrable_directed hF hn hs h hij.symm)
  · exact (integrable_finset_sum _ fun i _ => (hp.mean hF hs h.diff.continuous hJ i).1).div_const _

/-- Lemma 4.2 with no extra hypothesis on the mean field or pair integrals. -/
theorem rewrite_gaussian (hp : HasWeakRelativeScore F f P)
    (hF : Integrable F) (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f) (hc : Continuous f)
    (hg : ContDiff ℝ 1 (logGradient f)) (h : FluxBounds f G H) :
    integratedDefect f F = integratedFluxDefect F P (collisionFlux f) (meanFlux f) :=
  hp.rewrite_defect hF hn hs hg h (h.meanFlux_contDiff (hf.fluxWeight hl hL) hc hg)

end HasWeakRelativeScore
end FengWangKac
