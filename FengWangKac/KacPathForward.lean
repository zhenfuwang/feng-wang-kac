import FengWangKac.KacPathBasic
import FengWangKac.ParticlePDF
import FengWangKac.KacDiffusionGenerator
import FengWangKac.GeneratorIntegral

/-!
# From the integrated martingale problem to the master equation

Take the initial multiplier equal to one. Absolute continuity of the
one-time laws transfers the singular generator identity and the required
integrability statements to their Radon–Nikodym representatives.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac.KacPathIdentity

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℝ → Ω → Configuration N}

theorem forward (h : KacPathIdentity μ X KacDiffusion.generator)
    (ha : ∀ t, 0 ≤ t → μ.map (X t) ≪ volume) :
    IsWeakKacSolution (fun t => particlePDF μ (X t)) := by
  apply (KacDiffusion.weak_iff_ito (fun t _ => particlePDF.nonneg μ (X t))
    (fun t ht => particlePDF.mass (h.measurable t ht) (ha t ht))).mpr
  intro φ hφ hk t ht
  have hg : AEStronglyMeasurable (KacDiffusion.generator φ) volume :=
    (kacGenerator_integral φ hφ hk).1.aestronglyMeasurable.congr
      (KacDiffusion.generator_eq_ae hφ).symm
  have hw := h.weak φ hφ hk (fun _ => 1) continuous_const
    ⟨1,fun _ => by simp⟩ t ht
  simp only [mul_one] at hw
  have he : (fun s => ∫ x, KacDiffusion.generator φ (X s x) ∂μ) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun s => ∫ V, KacDiffusion.generator φ V * particlePDF μ (X s) V) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact particlePDF.expectation (h.measurable s hs.1.le) (ha s hs.1.le) hg
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hw.1,ae_restrict_mem measurableSet_Icc] with s hi hs
    exact particlePDF.integrable_product (h.measurable s hs.1) (ha s hs.1) hg hi
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hw.2.1).congr he
  · have hc := hφ.continuous.aestronglyMeasurable (μ := volume)
    have hid := hw.2.2
    rw [particlePDF.expectation (h.measurable t ht) (ha t ht) hc,
      particlePDF.expectation (h.measurable 0 le_rfl) (ha 0 le_rfl) hc,
      intervalIntegral.integral_of_le ht,integral_congr_ae he] at hid
    rw [intervalIntegral.integral_of_le ht]
    exact hid

end FengWangKac.KacPathIdentity
