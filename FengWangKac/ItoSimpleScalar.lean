import FengWangKac.ItoIndicatorApprox
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! # Pointwise simple approximation with error dominated by the coefficient -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

theorem simple_scalar {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    ∃ F : ℕ → α → ℝ, (∀ n, Measurable (F n)) ∧ (∀ n, (range (F n)).Finite) ∧
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ∀ n x, ‖f x - F n x‖ ≤ ‖f x‖ := by
  refine ⟨fun n => SimpleFunc.approxOn f hf univ 0 (mem_univ _) n,
    fun n => SimpleFunc.measurable _, fun n => SimpleFunc.finite_range _,
    fun x => SimpleFunc.tendsto_approxOn hf _ (subset_closure (mem_univ _)),?_⟩
  intro n x
  have h := SimpleFunc.edist_approxOn_le hf (mem_univ (0 : ℝ)) x n
  rw [edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff (dist_nonneg),
    dist_comm,dist_eq_norm,dist_zero_left] at h
  exact h

theorem Approximable.sum {ι : Type*} (h : Family Q ℱ S) (I : Finset ι)
    {F : ι → ℝ × Ω → E} (hf : ∀ i, Approximable Q S (F i)) :
    Approximable Q S (∑ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using approx_zero h
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih h

end FengWangKac.Ito
