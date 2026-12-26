import FengWangKac.EntropyEvolution
import FengWangKac.FluxRewriteMean

/-!
# Spatial inputs for Lemma 3.4 on a Gaussian profile

Smoothness and the Gaussian bounds give regularity of the two test fields.
The weak score and low-energy support control the inverse separation and
hence every directed pair defect.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {l U G H K : ℝ} {f : Velocity → ℝ} {F : Configuration N → ℝ}
  {P : Configuration N → Configuration N}

theorem contDiff_logGradient (hp : ∀ v, 0 < f v) (hc : ContDiff ℝ (1 + 1) f) :
    ContDiff ℝ 1 (logGradient f) := by
  have hh : ContDiff ℝ (1 + 1) (logDensity f) := hc.log fun v => (hp v).ne'
  exact (toDual ℝ Velocity).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hh.fderiv_right (m := 1) le_rfl)

theorem GaussianProfile.meanFlux_regular (hf : GaussianProfile l U f)
    (hl : 0 < l) (hU : 0 < U) (hc : ContDiff ℝ (1 + 1) f) (hb : FluxBounds f G H) :
    ContDiff ℝ 1 (meanFlux f) :=
  hb.meanFlux_contDiff (hf.fluxWeight hl hU) hc.continuous (contDiff_logGradient hf.pos hc)

theorem SpatialEntropyData.of_profile (hf : GaussianProfile l U f)
    (hl : 0 < l) (hU : 0 < U) (hc : ContDiff ℝ (1 + 1) f) (hb : FluxBounds f G H)
    (hF : Integrable F) (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (hP : HasWeakRelativeScore F f P)
    (ha : Integrable (dissipationDensity F (absoluteScore f P))) :
    SpatialEntropyData F f P :=
  ⟨hP, contDiff_logGradient hf.pos hc, ⟨_, _, hb⟩,
    fun _ _ hij => hP.integrable_directed hF hn hs hb hij, ha,
    hf.meanFlux_regular hl hU hc hb⟩

end FengWangKac
