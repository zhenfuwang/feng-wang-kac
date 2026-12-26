import FengWangKac.SharpLocalInfo

/-!
# Conditional density and row entropy

On a null row we use the reference law as the conditional law. Its
likelihood is one there. All integrals on this row are weighted by zero.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ}

def rowKernel (a : α → ℝ) (b : α × α → ℝ) (z : α × α) :=
  if a z.1 = 0 then (1 : ℝ) else b z / a z.1

namespace TwoLabels

omit [IsProbabilityMeasure μ] in
theorem kernel_meas (h : TwoLabels μ r a b) : Measurable (rowKernel a b) :=
  Measurable.ite (measurableSet_eq_fun (h.ma.comp measurable_fst) measurable_const)
    measurable_const (h.mb.div (h.ma.comp measurable_fst))

omit [IsProbabilityMeasure μ] in
theorem kernel_nonneg (h : TwoLabels μ r a b) (z : α × α) : 0 ≤ rowKernel a b z := by
  unfold rowKernel
  split
  · exact zero_le_one
  exact div_nonneg (h.nb z) (h.na _)

theorem kernel_mass (h : TwoLabels μ r a b) :
    ∀ᵐ x ∂μ, (∫ y, rowKernel a b (x,y) ∂μ) = 1 := by
  filter_upwards [h.marginal h.count] with x hx
  by_cases hz : a x = 0
  · simp [rowKernel,hz]
  simp only [rowKernel,hz,if_false]
  rw [integral_div,hx,div_self hz]

theorem kernel_entropy (h : TwoLabels μ r a b) :
    Integrable (fun z => b z * log (rowKernel a b z)) (μ.prod μ) := by
  refine (h.eb.sub h.log_first.1).congr ?_
  filter_upwards [h.zeros] with z hz
  by_cases hb : b z = 0
  · simp [hb]
  have ha := (mul_ne_zero_iff.mp (mt hz hb)).1
  simp only [Pi.sub_apply,rowKernel,ha,if_false,log_div hb ha,mul_sub]

theorem row_formula (h : TwoLabels μ r a b) :
    row a b =ᵐ[μ.prod μ] fun z => b z * log (rowKernel a b z) - b z + a z.1 := by
  filter_upwards [h.zeros] with z hz
  by_cases hb : b z = 0
  · simp [row,Λ,hb]
  have ha := (mul_ne_zero_iff.mp (mt hz hb)).1
  simp [row,Λ,rowKernel,ha]

theorem row_integrable (h : TwoLabels μ r a b) :
    Integrable (row a b) (μ.prod μ) := by
  have ha : Integrable (fun z : α × α => a z.1) (μ.prod μ) := by
    simpa using h.int_a.mul_prod (integrable_const (μ := μ) (1:ℝ))
  exact ((h.kernel_entropy.sub h.int_b).add ha).congr h.row_formula.symm

end TwoLabels
end FengWangKac.Sharp
