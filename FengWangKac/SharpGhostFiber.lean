import FengWangKac.SharpGhostDouble

/-!
# Integrating conditional bounds with a shared auxiliary variable
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


variable [SFinite μ] [SFinite ν]

theorem fiber_domination {f : α × β → ℝ} {g : (α × α) × β → ℝ}
    (hf : StronglyMeasurable f) (hg : Integrable g ((μ.prod μ).prod ν))
    (h : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ f (x,t) ∧ f (x,t) ≤ ∫ y, g ((x,y),t) ∂μ) :
    Integrable f (μ.prod ν) ∧ (∫ z, f z ∂μ.prod ν) ≤ ∫ z, g z ∂(μ.prod μ).prod ν := by
  have hh : ∀ᵐ t ∂ν, Integrable (fun x => f (x,t)) μ ∧
      ‖∫ x, f (x,t) ∂μ‖ ≤ (∫ z, g (z,t) ∂μ.prod μ) := by
    filter_upwards [h,hg.prod_left_ae] with t ht hi
    have hf' : StronglyMeasurable (fun x => f (x,t)) :=
      hf.comp_measurable (measurable_id.prodMk measurable_const)
    have hfi : Integrable (fun x => f (x,t)) μ := by
      refine hi.integral_prod_left.mono' hf'.aestronglyMeasurable ?_
      filter_upwards [ht] with x hx
      rw [Real.norm_of_nonneg hx.1]
      exact hx.2
    refine ⟨hfi,?_⟩
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae (ht.mono fun _ hx => hx.1)),
      integral_prod _ hi]
    exact integral_mono_ae hfi hi.integral_prod_left (ht.mono fun _ hx => hx.2)
  have hfi : Integrable f (μ.prod ν) := by
    apply integrable_swap_iff.mp
    exact nonneg_fubini (hf.comp_measurable measurable_swap).aestronglyMeasurable
      (h.mono fun _ ht => ht.mono fun _ hx => hx.1) (hh.mono fun _ ht => ht.1)
      (hg.integral_prod_right.mono' hf.integral_prod_left'.aestronglyMeasurable
        (hh.mono fun _ ht => ht.2))
  refine ⟨hfi,?_⟩
  rw [integral_prod_symm _ hfi,integral_prod_symm _ hg]
  exact integral_mono_ae hfi.integral_prod_right hg.integral_prod_right
    (hh.mono fun _ ht => (le_abs_self _).trans ht.2)

end FengWangKac.Sharp.Ghost
