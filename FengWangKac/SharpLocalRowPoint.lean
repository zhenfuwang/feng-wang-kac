import FengWangKac.SharpLocalRowProduct
import FengWangKac.SharpLocalRowObservable

/-!
# A pointwise comparison with the conditional product

Testing against the product of the conditional kernels avoids a negative
logarithm of the first marginal. The product itself integrates to one.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp
open Rosenthal Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ} {U : Set α}

theorem TwoLabels.row_point (h : TwoLabels μ r a b) (hi : Integrable r (law μ m))
    (hn : 0 ≤ᵐ[law μ m] r) (hu : MeasurableSet U) (i : Fin m) :
    ∀ᵐ X ∂law μ m, (∑ j ∈ univ.erase i, r X * rowTest a b U (X i,X j)) ≤
      logCost (r X) * U.indicator (fun _ => (1:ℝ)) (X i) +
      U.indicator (fun _ => (1:ℝ)) (X i) * rowProduct (rowKernel a b) i X := by
  have he : ∀ᵐ X ∂law μ m, ∀ j, i ≠ j → r X ≠ 0 → rowKernel a b (X i,X j) ≠ 0 := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    filter_upwards [(h.row_observable hi hn hu i j hij).2.2] with X hx
    exact fun _ => hx
  filter_upwards [he,hn] with X hx hv
  change 0 ≤ r X at hv
  have hp : 0 ≤ rowProduct (rowKernel a b) i X := prod_nonneg fun _ _ => h.kernel_nonneg _
  by_cases hm : X i ∈ U
  swap
  · simp [rowTest,hm]
  simp only [rowTest,Set.indicator_of_mem hm,one_mul,mul_one,← mul_sum]
  by_cases hz : r X = 0
  · simpa [logCost,hz] using hp
  have hv' (j) (hj : j ∈ univ.erase i) := hx j (mem_erase.mp hj).1.symm hz
  have hne : rowProduct (rowKernel a b) i X ≠ 0 := prod_ne_zero_iff.mpr hv'
  rw [← Real.log_prod _ _ hv']
  have hlam := lambda_pos_ref hv (lt_of_le_of_ne hp (Ne.symm hne))
  unfold Λ at hlam
  rw [log_div hz hne] at hlam
  unfold logCost
  unfold rowProduct at hlam ⊢
  linarith only [hlam,hv,mul_le_mul_of_nonneg_left (le_max_right 0 (log (r X))) hv]

end FengWangKac.Sharp
