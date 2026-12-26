import FengWangKac.SharpLocalKernel

/-!
# A row test on the particle law

Restrict the first label to a measurable set U. The linear terms in the
relative entropy cancel because the two marginals agree on U.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp
open Rosenthal Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ} {U : Set α}

def rowTest (a : α → ℝ) (b : α × α → ℝ) (U : Set α) (z : α × α) :=
  U.indicator (fun _ => (1:ℝ)) z.1 * log (rowKernel a b z)

namespace TwoLabels

theorem row_test (h : TwoLabels μ r a b) (hu : MeasurableSet U) :
    Integrable (fun z => b z * rowTest a b U z) (μ.prod μ) ∧
    (∫ z, b z * rowTest a b U z ∂μ.prod μ) =
      ∫ z in U ×ˢ univ, row a b z ∂μ.prod μ := by
  let V : Set (α × α) := U ×ˢ univ
  have hv : MeasurableSet V := hu.prod MeasurableSet.univ
  let g := fun z => b z * log (rowKernel a b z)
  have he : (fun z => b z * rowTest a b U z) = V.indicator g := by
    funext z
    by_cases hz : z.1 ∈ U <;> simp [rowTest,V,g,hz]
  rw [he]
  refine ⟨h.kernel_entropy.indicator hv,?_⟩
  rw [integral_indicator hv]
  have ia : Integrable (fun z : α × α => a z.1) (μ.prod μ) := by
    simpa using h.int_a.mul_prod (integrable_const (μ := μ) (1:ℝ))
  have ie : (∫ z in U ×ˢ univ, b z ∂μ.prod μ) = ∫ z in U ×ˢ univ, a z.1 ∂μ.prod μ := by
    rw [setIntegral_prod b h.int_b.integrableOn,setIntegral_prod _ ia.integrableOn]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (h.marginal h.count)] with x hx
    simpa using hx
  have hg : Integrable (fun z => g z - b z) (μ.prod μ) := h.kernel_entropy.sub h.int_b
  rw [integral_congr_ae (ae_restrict_of_ae h.row_formula),
    integral_add hg.integrableOn ia.integrableOn,
    integral_sub h.kernel_entropy.integrableOn h.int_b.integrableOn,ie]
  exact (sub_add_cancel _ _).symm

end TwoLabels
end FengWangKac.Sharp
