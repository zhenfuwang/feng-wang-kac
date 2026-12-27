import FengWangKac.BoltzmannJumpEntropy

/-! # The extended jump cost and the positive-support criterion -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F G : α → ℝ} {J : Jump μ}

namespace Jump

def extendedFlux (J : Jump μ) (F G : α → ℝ) (z : α × Direction) :=
  ENNReal.ofReal (G z.1) * extendedEll (likelihood F G z.1)
    (likelihood F G (J.target z))

def totalCost (J : Jump μ) (F G : α → ℝ) :=
  ∫⁻ z, J.extendedFlux F G z ∂J.law

private theorem measurable_cost {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {e : ℝ × ℝ → ℝ≥0∞} (hh : Measurable e)
    {p q g : β → ℝ} (hg : AEMeasurable g ν) (hp : AEMeasurable p ν)
    (hq : AEMeasurable q ν) :
    AEMeasurable (fun z => ENNReal.ofReal (g z) * e (p z,q z)) ν := by
  have he := hh.comp_aemeasurable (hp.prodMk hq)
  simp only [Function.comp_def] at he
  exact hg.ennreal_ofReal.mul he

theorem measurable_extended (J : Jump μ) (hm : AEStronglyMeasurable F μ)
    (hn : AEStronglyMeasurable G μ) : AEMeasurable (J.extendedFlux F G) J.law := by
  have hp : AEStronglyMeasurable (likelihood F G) μ := (hm.aemeasurable.div
    hn.aemeasurable).aestronglyMeasurable
  exact measurable_cost ell_lsc.measurable (J.source_meas hn).aemeasurable (J.source_meas hp).aemeasurable
    (J.target_meas hp).aemeasurable

theorem support_of_cost (hm : AEStronglyMeasurable F μ) (hn : AEStronglyMeasurable G μ)
    (hf : ∀ᵐ a ∂μ, 0 ≤ F a) (hg : ∀ a, 0 < G a) (hi : J.totalCost F G ≠ ∞) :
    ∀ᵐ z ∂J.law, 0 < F z.1 → 0 < F (J.target z) := by
  filter_upwards [ae_lt_top' (J.measurable_extended hm hn) hi,J.ae_target hf] with z hz hp
  intro h
  by_contra! h'
  have he : likelihood F G (J.target z) = 0 := by rw [likelihood,h'.antisymm hp,zero_div]
  have hx : 0 < likelihood F G z.1 := div_pos h (hg _)
  rw [extendedFlux,he,extendedEll_zero_right hx,ENNReal.mul_top
    (ENNReal.ofReal_pos.mpr (hg _)).ne'] at hz
  exact lt_irrefl _ hz

theorem FiniteTerms.cost_eq (h : J.FiniteTerms F G) (hf : ∀ᵐ a ∂μ, 0 ≤ F a)
    (hg : ∀ a, 0 < G a) :
    J.totalCost F G = ENNReal.ofReal (∫ z, J.costFlux F G z ∂J.law) := by
  have he := h.pointwise hf hg
  rw [ofReal_integral_eq_lintegral_ofReal h.cost (he.mono fun _ hz => hz.1)]
  exact lintegral_congr_ae (he.mono fun _ hz => hz.2.symm)

theorem FiniteTerms.cost_nonneg (h : J.FiniteTerms F G) (hf : ∀ᵐ a ∂μ, 0 ≤ F a)
    (hg : ∀ a, 0 < G a) : 0 ≤ ∫ z, J.costFlux F G z ∂J.law :=
  integral_nonneg_of_ae ((h.pointwise hf hg).mono fun _ hz => hz.1)

end Jump
end FengWangKac.Boltzmann
