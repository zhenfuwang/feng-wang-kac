import FengWangKac.BoltzmannJump

/-! # Integration of a reversible jump with bounded total frequency -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace Jump

variable {J : Jump μ} {L C : ℝ} {f g : α → ℝ} {H : α × Direction → ℝ}

theorem ae_first (J : Jump μ) {p : α → Prop} (h : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ x ∂J.law, p x.1 := by
  have hac : J.law ≪ μ.prod surface := withDensity_absolutelyContinuous _ _
  exact hac.ae_le (Measure.quasiMeasurePreserving_fst.ae h)

theorem ae_target (J : Jump μ) {p : α → Prop} (h : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ x ∂J.law, p (J.target x) := by
  have he := J.balanced.quasiMeasurePreserving.ae (J.ae_first h)
  exact he

theorem source_meas (J : Jump μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => f x.1) J.law :=
  hf.comp_fst.mono_ac (withDensity_absolutelyContinuous _ _)

theorem target_meas (J : Jump μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => f (J.target x)) J.law :=
  (J.source_meas hf).comp_quasiMeasurePreserving J.balanced.quasiMeasurePreserving

theorem Bounded.source (hb : J.Bounded L) (hf : Integrable f μ) :
    Integrable (fun x => f x.1) J.law := by
  rw [law_integrable]
  apply (integrable_prod_iff
    (J.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst)).mpr
  refine ⟨ae_of_all _ fun a => (hb.integrable a).mul_const (f a),?_⟩
  change Integrable (fun a => ∫ σ, ‖J.rate (a,σ) * f a‖ ∂surface) μ
  simp_rw [norm_mul,Real.norm_of_nonneg (J.nonneg _),integral_mul_const]
  exact hf.norm.bdd_mul J.frequency_meas.aestronglyMeasurable
    ⟨L,fun a => (Real.norm_of_nonneg (J.frequency_nonneg a)).trans_le (hb.bound a)⟩

theorem Bounded.target (hb : J.Bounded L) (hf : Integrable f μ) :
    Integrable (fun x => f (J.target x)) J.law := by
  have he := J.balanced.integrable_comp_of_integrable (hb.source hf)
  exact he

theorem Bounded.move (hb : J.Bounded L) (hf : Integrable f μ) :
    Integrable (J.move f) J.law :=
  (hb.target hf).sub (hb.source hf)

theorem Bounded.generator (hb : J.Bounded L) (hf : Integrable f μ) :
    Integrable (J.generator f) μ :=
  (J.law_integrable.mp (hb.move hf)).integral_prod_left

variable [SFinite μ]

theorem disintegrate (h : Integrable H J.law) :
    (∫ x, H x ∂J.law) = ∫ a, (∫ σ, J.rate (a,σ) * H (a,σ) ∂surface) ∂μ := by
  rw [law_integral,integral_prod _ (J.law_integrable.mp h)]

theorem Bounded.source_integral (hb : J.Bounded L) (hf : Integrable f μ) :
    (∫ x, f x.1 ∂J.law) = ∫ a, J.frequency a * f a ∂μ := by
  rw [disintegrate (hb.source hf)]
  simp only [frequency,integral_mul_const]

theorem Bounded.target_integral (hb : J.Bounded L) (hf : Integrable f μ) :
    (∫ x, f (J.target x) ∂J.law) = ∫ a, J.frequency a * f a ∂μ :=
  (J.balanced.integral_comp' (fun x => f x.1)).trans (hb.source_integral hf)

theorem Bounded.mass (hb : J.Bounded L) (hf : Integrable f μ) :
    (∫ a, J.generator f a ∂μ) = 0 := by
  change (∫ a, (∫ σ, J.rate (a,σ) * J.move f (a,σ) ∂surface) ∂μ) = 0
  rw [← disintegrate (hb.move hf)]
  unfold Jump.move
  rw [integral_sub (hb.target hf) (hb.source hf),
    hb.target_integral hf,hb.source_integral hf,sub_self]

end Jump
end FengWangKac.Boltzmann
