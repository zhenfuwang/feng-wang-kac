import FengWangKac.SharpLocalMarginal
import FengWangKac.SharpPairData

/-!
# Entropy of the pair relative to the product of its marginals

All logarithms are integrated with their actual densities. The support
lemma justifies the quotient identity used below even when a marginal
can vanish.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ}

structure TwoLabels (μ : Measure α) (r : (Fin m → α) → ℝ) (a : α → ℝ)
    (b : α × α → ℝ) : Prop extends LabelTests μ r a b where
  count : 2 ≤ m
  ma : Measurable a
  mb : Measurable b
  na : ∀ x, 0 ≤ a x
  nb : ∀ z, 0 ≤ b z
  symm : ∀ x y, b (x,y) = b (y,x)
  ea : Integrable (fun x => a x * log (a x)) μ
  eb : Integrable (fun z => b z * log (b z)) (μ.prod μ)

namespace TwoLabels

theorem zeros (h : TwoLabels μ r a b) :
    ∀ᵐ z ∂μ.prod μ, a z.1 * a z.2 = 0 → b z = 0 :=
  h.support h.count h.na h.nb h.symm

omit [IsProbabilityMeasure μ] in
theorem log_first (h : TwoLabels μ r a b) :
    Integrable (fun z => b z * log (a z.1)) (μ.prod μ) ∧
    (∫ z, b z * log (a z.1) ∂μ.prod μ) = ∫ x, a x * log (a x) ∂μ := by
  have hf := weighted_map h.int_b (ae_of_all _ h.nb) h.int_a (ae_of_all _ h.na)
    measurable_fst (h.first h.count)
  have he := weighted_observable h.int_b (ae_of_all _ h.nb) h.int_a (ae_of_all _ h.na)
    hf h.ma.log
  exact ⟨he.1.mpr h.ea,he.2⟩

theorem log_second (h : TwoLabels μ r a b) :
    Integrable (fun z => b z * log (a z.2)) (μ.prod μ) ∧
    (∫ z, b z * log (a z.2) ∂μ.prod μ) = ∫ x, a x * log (a x) ∂μ := by
  let g (z : α × α) := b z * log (a z.1)
  have he : (fun z : α × α => b z * log (a z.2)) = g ∘ Prod.swap := by
    funext z
    exact congrArg (· * log (a z.2)) (h.symm z.1 z.2)
  rw [he]
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  exact ⟨(hs.integrable_comp h.log_first.1.aestronglyMeasurable).mpr h.log_first.1,
    (integral_prod_swap g).trans h.log_first.2⟩

omit [IsProbabilityMeasure μ] in
theorem mass_pair (h : TwoLabels μ r a b) : (∫ z, b z ∂μ.prod μ) = 1 := by
  simpa [h.mass] using h.first h.count _ (Test.const 1)

theorem one_info (h : TwoLabels μ r a b) :
    Integrable (fun x => Λ (a x) 1) μ ∧
    (∫ x, Λ (a x) 1 ∂μ) = ∫ x, a x * log (a x) ∂μ := by
  simp only [Λ,div_one]
  refine ⟨(h.ea.sub h.int_a).add (integrable_const _),?_⟩
  have hs : Integrable (fun x => a x * log (a x) - a x) μ := h.ea.sub h.int_a
  rw [integral_add hs (integrable_const 1),integral_sub h.ea h.int_a,h.mass]
  simp

end TwoLabels
end FengWangKac.Sharp
