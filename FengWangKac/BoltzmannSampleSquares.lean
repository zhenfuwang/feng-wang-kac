import FengWangKac.BoltzmannLocalizedComparison
import Mathlib.MeasureTheory.Function.L2Space

/-! # Orthogonality and sampling from a product law -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

theorem orthogonal_sum {β ι : Type*} [MeasurableSpace β] {ν : Measure β}
    (I : Finset ι) (u : ι → β → ℝ)
    (h : ∀ i ∈ I, MemLp (u i) 2 ν)
    (he : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∫ z, u i z * u j z ∂ν) = 0) :
    Integrable (fun z => (∑ i ∈ I, u i z)^2) ν ∧
    (∫ z, (∑ i ∈ I, u i z)^2 ∂ν) = ∑ i ∈ I, ∫ z, u i z ^ 2 ∂ν := by
  have hi (i) (hi : i ∈ I) (j) (hj : j ∈ I) : Integrable (fun z => u i z * u j z) ν :=
    (h i hi).integrable_mul (h j hj)
  have hh (i) (hi' : i ∈ I) := integrable_finset_sum I (hi i hi')
  simp_rw [sq,sum_mul,mul_sum]
  refine ⟨integrable_finset_sum I hh,?_⟩
  rw [integral_finset_sum I hh]
  refine sum_congr rfl fun i hi' => ?_
  rw [integral_finset_sum I (hi i hi')]
  exact sum_eq_single_of_mem i hi' fun j hj hji => he i hi' j hj hji.symm

theorem eval_law (μ : Measure α) [IsProbabilityMeasure μ] (i : Fin n) :
    MeasurePreserving (fun X => X i) (law μ n) μ :=
  measurePreserving_eval (fun _ : Fin n => μ) i

theorem pair_law {i j : Fin n} (hij : i ≠ j) (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun X => (X i,X j)) (law μ n) (μ.prod μ) := by
  have hm : Measurable (fun X : Fin n → α => (X i,X j)) := by fun_prop
  have hp := (eval_law μ i).prod (eval_law μ j)
  refine ⟨hm,?_⟩
  rw [← (mix_law (μ := μ) {j}).map_eq,Measure.map_map hm (mix_measurable _)]
  have he : (fun X : Fin n → α => (X i,X j)) ∘
      (fun z : Copies n α => mix {j} z.1 z.2) =
      Prod.map (fun X => X i) (fun X => X j) := by
    funext z
    simp [mix,hij,Prod.map]
  rw [he]
  exact hp.map_eq

omit [IsProbabilityMeasure μ] in
theorem pull_integral {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {k : α → β} {φ : β → ℝ} (h : MeasurePreserving k μ ν)
    (hi : Integrable φ ν) : (∫ x, φ (k x) ∂μ) = ∫ z, φ z ∂ν := by
  have he := integral_map h.measurable.aemeasurable
    (show AEStronglyMeasurable φ (Measure.map k μ) from h.map_eq.symm ▸ hi.1)
  rw [h.map_eq] at he
  exact he.symm

end FengWangKac.Boltzmann.Sums
