import FengWangKac.SharpDualResponse

/-! # The centered affine observable of a Coulomb difference -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux

variable {l H : ℝ} {f : Velocity → ℝ} {φ : Velocity → Velocity}

theorem modeFlux_le (φ : Velocity → Velocity) (z : Velocity × Velocity) :
    ‖modeFlux φ z‖ ≤ ‖lifted φ z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [lifted,raiseDual_sq]
  exact pullback_dual _ _

theorem response_eq {μ : Measure Velocity} (hφ : Measurable φ) (y : Velocity)
    (hi : Integrable (fun x => lifted φ (x,y)) μ) :
    modeResponse μ φ y = ∫ x, modeFlux φ (x,y) ∂μ := by
  have hm : Measurable (fun x : Velocity => (x,y)) := measurable_id.prodMk measurable_const
  have hf : Integrable (fun x => flux φ (x,y)) μ :=
    hi.mono ((flux_measurable hφ).comp hm).aestronglyMeasurable
      (ae_of_all _ fun x => norm_le_raised _ _)
  exact ((pullback y).integral_comp_comm hf).symm

theorem modeResponse_square (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (hφ : Measurable φ) (hi : Integrable (cost φ) (hf.toPositiveDensity.law : Measure Velocity))
    (y : Velocity) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    ‖modeResponse μ φ y‖^2 ≤ 2 * ((∫ x, cost φ x ∂μ) + cost φ y) * farCost l H 1 := by
  intro μ
  obtain ⟨hj,hb⟩ := row_square hl hh hf hφ hi y
  rw [response_eq hφ y hj]
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans hb
  exact norm_integral_le_of_norm_le hj.norm (ae_of_all _ fun x => modeFlux_le φ (x,y))

theorem lifted_integrable (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (hφ : Measurable φ) (hi : Integrable (cost φ) (hf.toPositiveDensity.law : Measure Velocity)) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (lifted φ) (μ.prod μ) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hm : AEStronglyMeasurable (lifted φ) (μ.prod μ) :=
    (measurable_lifted hφ).aestronglyMeasurable
  have hw := row_square hl hh hf hφ hi
  refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ fun y => (hw y).1,?_⟩
  let M := ∫ x, cost φ x ∂μ
  have hc : Integrable (fun y => 1 + 2 * (M + cost φ y) * farCost l H 1) μ :=
    (integrable_const _).add'' ((((integrable_const M).add'' hi).const_mul _).mul_const _)
  refine hc.mono' hm.norm.prod_swap.integral_prod_right' ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hb : (∫ x, ‖lifted φ (x,y)‖ ∂μ)^2 ≤ 2 * (M + cost φ y) * farCost l H 1 := (hw y).2
  nlinarith only [hb,sq_nonneg ((∫ x, ‖lifted φ (x,y)‖ ∂μ)-1)]

theorem modeResponse_centered (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (hφ : Measurable φ) (hi : Integrable (cost φ) (hf.toPositiveDensity.law : Measure Velocity)) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (modeResponse μ φ) μ ∧ (∫ y, modeResponse μ φ y ∂μ) = 0 := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hj : Integrable (modeFlux φ) (μ.prod μ) :=
    (lifted_integrable hl hh hf hφ hi).mono (modeFlux_measurable hφ).aestronglyMeasurable
      (ae_of_all _ (modeFlux_le _))
  have he : modeResponse μ φ = fun y => ∫ x, modeFlux φ (x,y) ∂μ :=
    funext fun y => response_eq hφ y (row_square hl hh hf hφ hi y).1
  rw [he,← integral_prod_symm _ hj]
  refine ⟨hj.integral_prod_right,?_⟩
  have hs : (∫ z, modeFlux φ z ∂μ.prod μ) = -(∫ z, modeFlux φ z ∂μ.prod μ) := by
    rw [← integral_neg]
    refine (integral_prod_swap _).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun z => modeFlux_swap φ z.2 z.1)
  have hz := eq_neg_iff_add_eq_zero.mp hs
  rw [← two_smul ℝ,smul_eq_zero] at hz
  exact hz.resolve_left (by norm_num)

end FengWangKac.Sharp.DualFlux
