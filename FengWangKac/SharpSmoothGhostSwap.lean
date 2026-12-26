import FengWangKac.SharpSmoothGhostWeighted
import FengWangKac.SharpRosenthalProduct

/-!
# Swapping coordinates with independent copies

A simultaneous swap on any subset of the labels preserves the joint
product measure. Consequently pointwise comparisons of finite sums
over all swap patterns give integral comparisons.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {n : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]

abbrev doubleLaw (μ : Measure α) (n : ℕ) := (law μ n).prod (law μ n)

def exchange (s : Mask n) (z : (Fin n → α) × (Fin n → α)) :=
  (mix s z.1 z.2, mix s z.2 z.1)

theorem exchange_law (s : Mask n) :
    MeasurePreserving (exchange s) (doubleLaw μ n) (doubleLaw μ n) := by
  let F (i : Fin n) : α × α → α × α := if i ∈ s then Prod.swap else id
  have hp (i : Fin n) : MeasurePreserving (F i) (μ.prod μ) (μ.prod μ) := by
    unfold F
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have hi := measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ.prod μ) hp
  have hj := measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ => μ) (fun _ => μ)
  let e := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  have he : exchange (α := α) s = (e ∘ (fun a i => F i (a i))) ∘ e.symm := by
    funext z
    apply Prod.ext <;> funext i
    · change (if i ∈ s then z.2 i else z.1 i) = (F i (z.1 i,z.2 i)).1
      by_cases h : i ∈ s <;> simp [F,h]
    · change (if i ∈ s then z.1 i else z.2 i) = (F i (z.1 i,z.2 i)).2
      by_cases h : i ∈ s <;> simp [F,h]
  rw [he]
  exact (hj.comp hi).comp (hj.symm _)

theorem exchange_integral (s : Mask n) {f : (Fin n → α) × (Fin n → α) → ℝ}
    (hf : Integrable f (doubleLaw μ n)) :
    (∫ z, f (exchange s z) ∂doubleLaw μ n) = ∫ z, f z ∂doubleLaw μ n := by
  have hp := exchange_law (μ := μ) s
  have hi := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable f (Measure.map _ _) from hp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hp.map_eq] at hi
  exact hi.symm

theorem signed_integral {f : (Fin n → α) × (Fin n → α) → ℝ}
    (hf : Integrable f (doubleLaw μ n)) :
    (∫ z, ∑ s, f (exchange s z) ∂doubleLaw μ n) =
      count n * ∫ z, f z ∂doubleLaw μ n := by
  rw [integral_finset_sum (f := fun s z => f (exchange s z)) univ fun s _ => (exchange_law s).integrable_comp_of_integrable hf]
  simp only [exchange_integral _ hf,sum_const,card_univ,nsmul_eq_mul,count]

theorem signed_comparison {f g : (Fin n → α) × (Fin n → α) → ℝ}
    (hf : Integrable f (doubleLaw μ n)) (hg : Integrable g (doubleLaw μ n))
    (h : ∀ᵐ z ∂doubleLaw μ n, (∑ s, f (exchange s z)) ≤ ∑ s, g (exchange s z)) :
    (∫ z, f z ∂doubleLaw μ n) ≤ ∫ z, g z ∂doubleLaw μ n := by
  apply (mul_le_mul_iff_right₀ (count_pos n)).mp
  rw [← signed_integral hf,← signed_integral hg]
  exact integral_mono_ae
    (integrable_finset_sum _ fun s _ => (exchange_law s).integrable_comp_of_integrable hf)
    (integrable_finset_sum _ fun s _ => (exchange_law s).integrable_comp_of_integrable hg) h

end FengWangKac.Sharp.Ghost
