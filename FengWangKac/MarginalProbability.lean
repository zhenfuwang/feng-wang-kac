import FengWangKac.ParticleFisherSpace
import FengWangKac.OriginalRates
import FengWangKac.Limit
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# From total variation to weak convergence of the marginal laws

Use the actual probability measure with the marginal density. The
observable estimate also works for bounded measurable tests.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace FengWangKac

variable {k : ℕ} {F G : Configuration k → ℝ}

def probabilityOfDensity (hn : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V, F V) = 1) :
    ProbabilityMeasure (Configuration k) := by
  refine ⟨ParticleFisher.law F,⟨?_⟩⟩
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  rw [ParticleFisher.law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,hm,ENNReal.ofReal_one]

theorem bounded_observation (hF : Integrable F) (hG : Integrable G)
    {φ : Configuration k → ℝ} (hm : Measurable φ) {B : ℝ} (hb : ∀ V, ‖φ V‖ ≤ B) :
    |(∫ V, φ V * F V) - ∫ V, φ V * G V| ≤ B * ∫ V, |F V - G V| := by
  rw [← integral_sub (hF.bdd_mul hm.aestronglyMeasurable ⟨B,hb⟩)
    (hG.bdd_mul hm.aestronglyMeasurable ⟨B,hb⟩),← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((hF.bdd_mul hm.aestronglyMeasurable ⟨B,hb⟩).sub
      (hG.bdd_mul hm.aestronglyMeasurable ⟨B,hb⟩)).norm
        ((hF.sub hG).abs.const_mul B) ?_)
  intro V
  simp only [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb V) (norm_nonneg _)

theorem weak_of_density_distance {M : ℕ → Configuration k → ℝ}
    (hp : ∀ n, EntropyPair (M n) G)
    (he : Tendsto (fun n => ∫ x, |M n x - G x|) atTop (𝓝 0)) :
    Tendsto (fun n => probabilityOfDensity (hp n).nonneg (hp n).mass) atTop
      (𝓝 (probabilityOfDensity (F := G) ((hp 0).pos.mono fun _ h => h.le)
        (hp 0).reference_mass)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  have hg : ∀ᵐ x ∂volume, 0 ≤ G x := (hp 0).pos.mono fun _ h => h.le
  change Tendsto (fun n => ∫ x, φ x ∂ParticleFisher.law (M n)) atTop
    (𝓝 (∫ x, φ x ∂ParticleFisher.law G))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : Tendsto (fun n => ‖φ‖ * ∫ x, |M n x - G x|) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul ‖φ‖
  filter_upwards [hsmall.eventually_lt_const hε] with n hn
  rw [Real.dist_eq,ParticleFisher.integral_law (hp n).integrable_left (hp n).nonneg,
    ParticleFisher.integral_law (hp n).integrable_right hg]
  exact lt_of_le_of_lt (bounded_observation (hp n).integrable_left (hp n).integrable_right
    φ.continuous.measurable φ.norm_coe_le_norm) hn

end FengWangKac
