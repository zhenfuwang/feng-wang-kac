import FengWangKac.ParticleFisherSpace
import FengWangKac.KacMomentumEnergy

/-!
# Densities of the one-time laws of a particle process

Use the Radon–Nikodym representative for each absolutely continuous law.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → Configuration N}

def particlePDF (μ : Measure Ω) (Y : Ω → Configuration N) (V : Configuration N) : ℝ :=
  ((μ.map Y).rnDeriv volume V).toReal

namespace particlePDF

theorem nonneg (μ : Measure Ω) (Y : Ω → Configuration N) :
    ∀ᵐ V ∂volume, 0 ≤ particlePDF μ Y V :=
  ae_of_all _ fun _ => ENNReal.toReal_nonneg

theorem integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Configuration N) :
    Integrable (particlePDF μ Y) :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

theorem law (ha : μ.map Y ≪ volume) : ParticleFisher.law (particlePDF μ Y) = μ.map Y := by
  have he : (fun V => ENNReal.ofReal (particlePDF μ Y V)) =ᵐ[volume] (μ.map Y).rnDeriv volume := by
    filter_upwards [Measure.rnDeriv_lt_top (μ.map Y) volume] with V hV
    exact ENNReal.ofReal_toReal hV.ne
  refine (withDensity_congr_ae he).trans ?_
  simpa only [Measure.singularPart_eq_zero_of_ac ha,zero_add] using
    Measure.singularPart_add_rnDeriv (μ.map Y) volume

theorem expectation (hm : AEMeasurable Y μ) (ha : μ.map Y ≪ volume)
    {g : Configuration N → ℝ} (hg : AEStronglyMeasurable g volume) :
    (∫ x, g (Y x) ∂μ) = ∫ V, g V * particlePDF μ Y V := by
  rw [← integral_map hm (hg.mono_ac ha),← law ha,
    ParticleFisher.integral_law (integrable μ Y) (nonneg μ Y)]

theorem mass (hm : AEMeasurable Y μ) (ha : μ.map Y ≪ volume) :
    (∫ V, particlePDF μ Y V) = 1 := by
  simpa using (expectation hm ha (g := fun _ => 1) aestronglyMeasurable_const).symm

theorem integrable_product (hm : AEMeasurable Y μ) (ha : μ.map Y ≪ volume)
    {g : Configuration N → ℝ} (hg : AEStronglyMeasurable g volume)
    (hi : Integrable (fun x => g (Y x)) μ) :
    Integrable (fun V => g V * particlePDF μ Y V) := by
  have h := (integrable_map_measure (hg.mono_ac ha) hm).mpr hi
  rw [← law ha] at h
  simpa only [smul_eq_mul,mul_comm] using
    ParticleFisher.integrable_law (integrable μ Y) (nonneg μ Y) h

end particlePDF
end FengWangKac
