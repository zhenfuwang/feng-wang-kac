import FengWangKac.SharpGhostScale

/-!
# The random scale and the cost of testing by a bounded likelihood
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def denominator (μ : Measure α) (W : α → ℝ) (x : α) :=
  W x + ∫ y, W y ∂μ

theorem bounded_scale {W : α → ℝ} {R : α × β → ℝ}
    (hw : Integrable W μ) (hm : Measurable R) (hp : ∀ z, 0 ≤ R z)
    (hb : ∃ b, ∀ z, R z ≤ b) :
    Integrable R (μ.prod ν) ∧
    Integrable (fun x => (∫ t, R (x,t) ∂ν) * W x) μ ∧
    Integrable (fun z => R z * denominator μ W z.1) (μ.prod ν) ∧
    (∫ z, R z * denominator μ W z.1 ∂μ.prod ν) =
      (∫ x, (∫ t, R (x,t) ∂ν) * W x ∂μ) + (∫ z, R z ∂μ.prod ν) * ∫ x, W x ∂μ := by
  have hn : ∃ b, ∀ z, ‖R z‖ ≤ b := by
    obtain ⟨b,h⟩ := hb
    exact ⟨b,fun z => (Real.norm_of_nonneg (hp z)).trans_le (h z)⟩
  have hi : Integrable R (μ.prod ν) := by
    obtain ⟨b,h⟩ := hn
    exact (integrable_const b).mono' hm.aestronglyMeasurable (ae_of_all _ h)
  have h₁ : Integrable (fun z => R z * W z.1) (μ.prod ν) := by
    exact (hw.comp_fst ν).bdd_mul hm.aestronglyMeasurable hn
  have hh := h₁.integral_prod_left
  simp_rw [integral_mul_const] at hh
  refine ⟨hi,hh,?_⟩
  simp only [denominator,mul_add]
  refine ⟨h₁.add'' (hi.mul_const _),?_⟩
  rw [integral_add h₁ (hi.mul_const _),integral_mul_const,integral_prod _ h₁]
  simp_rw [integral_mul_const]

end FengWangKac.Sharp.Ghost
