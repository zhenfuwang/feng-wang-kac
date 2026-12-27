import FengWangKac.BoltzmannMatchingSum
import FengWangKac.BoltzmannSampleSquares

/-! # Independence of the edges of a fixed matching under the product law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {P Q : α × α → ℝ} {E E' : Set (α × α)} {X Y : Fin n → α}

open Finset Sums Sharp.Rosenthal

def edgeWeights (P : α × α → ℝ) (X : Fin n → α) (e : Fin n × Fin n) :=
  P (X e.1,X e.2)

def weight (M : Finset (Fin n × Fin n)) (P : α × α → ℝ) (X : Fin n → α) :=
  ∏ e ∈ M, edgeWeights P X e

omit [MeasurableSpace α] in
theorem weight_mix (h : Valid I (insert e M)) (he : e ∉ M)
    (P : α × α → ℝ) (X Y : Fin n → α) :
    weight (insert e M) P (mix (ends e) X Y) = weight M P X * edgeWeights P Y e := by
  have hh (d : Fin n × Fin n) (hd : d ∈ M) : Disjoint (ends d) (ends e) :=
    h.separate (mem_insert_of_mem hd) (mem_insert_self _ _) (fun hz => he (hz ▸ hd))
  rw [weight,prod_insert he,mul_comm,weight]
  refine congrArg₂ _ (prod_congr rfl fun d hd => ?_) ?_
  · have hl := disjoint_left.mp (hh d hd) (show d.1 ∈ ends d by simp [ends])
    have hr := disjoint_left.mp (hh d hd) (show d.2 ∈ ends d by simp [ends])
    simp [edgeWeights,mix,hl,hr]
  simp [edgeWeights,mix,ends]

theorem weight_product (h : Valid I M) (hi : Integrable P (μ.prod μ)) :
    Integrable (weight M P) (law μ n) ∧
      (∫ X, weight M P X ∂law μ n) = (∫ z, P z ∂μ.prod μ)^M.card := by
  induction M using Finset.induction_on with
  | empty => unfold weight; simp
  | @insert e M he ih =>
    obtain ⟨hi₀,he₀⟩ := ih (h.sub (subset_insert _ _))
    let A := fun X : Fin n → α => edgeWeights P X e
    have hp := pair_law (h.ordered e (mem_insert_self _ _)).ne μ
    have hi₁ : Integrable A (law μ n) := hp.integrable_comp_of_integrable hi
    have he₁ : (∫ X, A X ∂law μ n) = ∫ z, P z ∂μ.prod μ := pull_integral hp hi
    have hm : AEStronglyMeasurable (weight (insert e M) P) (law μ n) := by
      have hu : weight (insert e M) P = fun X => A X * weight M P X := by
        funext X
        rw [weight,prod_insert he]
        rfl
      rw [hu]
      exact hi₁.1.mul hi₀.1
    have hx := mix_law (μ := μ) (ends e)
    have hj : Integrable (weight (insert e M) P) (law μ n) := by
      apply (hx.integrable_comp hm).mp
      simp only [Function.comp_def,weight_mix h he]
      exact hi₀.mul_prod hi₁
    refine ⟨hj,?_⟩
    rw [← pull_integral hx hj,card_insert_of_notMem he,pow_succ]
    simp only [weight_mix h he]
    exact (integral_prod_mul (weight M P) A).trans (by rw [he₀,he₁])

theorem partition_product (I : Finset (Fin n)) (hi : Integrable P (μ.prod μ)) :
    Integrable (fun X => partition I (edgeWeights P X)) (law μ n) ∧
      (∫ X, partition I (edgeWeights P X) ∂law μ n) =
        partition I (fun _ => ∫ z, P z ∂μ.prod μ) := by
  have hu (M) (hM : M ∈ family I) := weight_product (mem_family.mp hM) hi
  have hj (M) (hM : M ∈ family I) := (hu M hM).1
  refine ⟨integrable_finset_sum _ hj,?_⟩
  change (∫ X, ∑ M ∈ family I, weight M P X ∂law μ n) = _
  rw [integral_finset_sum _ hj,partition]
  refine sum_congr rfl fun M hM => ?_
  rw [prod_const,(hu M hM).2]

end Matching

end FengWangKac.Boltzmann
