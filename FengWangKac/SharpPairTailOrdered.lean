import FengWangKac.SharpPairTailSquare

/-!
# Count the ordered distinct pairs in the negative logarithm term

The unbounded two-label test is integrable because it is dominated by
one plus the corresponding one-label square.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace FengWangKac.Sharp.Pair
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {a : α → ℝ} {b : α × α → ℝ} {r : (Fin m → α) → ℝ} {u A : ℝ}

theorem two_cost (ht : LabelTests μ r a b) (hl : Likelihood (law μ m) r u A)
    (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ z, 0 ≤ b z)
    (i j : Fin m) (hne : i ≠ j) :
    Integrable (fun z => b z * tailPair a z) (μ.prod μ) ∧
    Integrable (fun X => r X * tailPair a (X i,X j)) (law μ m) ∧
    (∫ X, r X * tailPair a (X i,X j) ∂law μ m) =
      (∫ z, b z * tailPair a z ∂μ.prod μ) := by
  have hm : Measurable (fun X : Fin m → α => (X i,X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hs := ae_of_all (μ.prod μ) hb₀
  have hp := weighted_map hl.integrable hl.nonneg ht.int_b hs hm (ht.two i j hne)
  have he := weighted_observable hl.integrable hl.nonneg ht.int_b hs hp (tailPair_measurable ha)
  have hi : Integrable (fun X => r X * tailPair a (X i,X j)) (law μ m) := by
    refine (hl.integrable.add (one_cost ht hl ha ha₀ j).1).mono'
      (hl.integrable.aemeasurable.mul
        ((tailPair_measurable ha).comp hm).aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hl.nonneg] with X hx
    rw [Real.norm_of_nonneg (mul_nonneg hx (tailPair_nonneg a _))]
    have h := mul_le_mul_of_nonneg_left (tailPair_le a (X i) (X j)) hx
    rwa [mul_add,mul_one] at h
  exact ⟨he.1.mp hi,hi,he.2⟩

theorem ordered_cost (ht : LabelTests μ r a b) (hl : Likelihood (law μ m) r u A)
    (hm : 2 ≤ m) (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ z, 0 ≤ b z) :
    Integrable (fun X => r X * pairSum a X) (law μ m) ∧
    (∫ X, r X * pairSum a X ∂law μ m) =
      (m:ℝ) * (m-1 : ℝ) * (∫ z, b z * tailPair a z ∂μ.prod μ) := by
  let f (i j : Fin m) (X : Fin m → α) := r X * tailPair a (X i,X j)
  have hf (i j) (hj : j ∈ univ.erase i) : Integrable (f i j) (law μ m) :=
    (two_cost ht hl ha ha₀ hb₀ i j ((mem_erase.mp hj).1.symm)).2.1
  have h₁ (i : Fin m) : Integrable (fun X => ∑ j ∈ univ.erase i, f i j X) (law μ m) :=
    integrable_finset_sum _ (hf i)
  have he : (fun X => r X * pairSum a X) =
      fun X => ∑ i, ∑ j ∈ univ.erase i, f i j X := by
    funext X
    simp only [pairSum,f,mul_sum]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => h₁ i),?_⟩
  rw [integral_finset_sum _ (fun i _ => h₁ i),mul_assoc]
  have h₂ (i : Fin m) : (∫ X, ∑ j ∈ univ.erase i, f i j X ∂law μ m) =
      (m-1:ℝ) * (∫ z, b z * tailPair a z ∂μ.prod μ) := by
    rw [integral_finset_sum _ (hf i)]
    refine Eq.trans (sum_congr rfl (fun j hj =>
      (two_cost ht hl ha ha₀ hb₀ i j (mem_erase.mp hj).1.symm).2.2)) ?_
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  simp_rw [h₂]
  simp

end FengWangKac.Sharp.Pair
