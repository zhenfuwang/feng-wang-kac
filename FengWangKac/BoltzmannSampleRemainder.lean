import FengWangKac.BoltzmannSampleClip

/-! # Recovering the unbounded square with a two-particle error -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Sample
open Sums Sharp Sharp.Rosenthal Sharp.Ghost

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]


def large (n : ℕ) (H : α × α → ℝ) (p : α × α) :=
  max (H p ^ 2 - √(n:ℝ)) 0

def pairTail (μ : Measure α) (n : ℕ) (H : α × α → ℝ) :=
  ∫ p, large n H p ∂μ.prod μ

omit [MeasurableSpace α] in
theorem split_square (hn : 0 < n) (H : α × α → ℝ) (p : α × α) :
    H p ^ 2 = √(n:ℝ) * clipped n H p + large n H p := by
  have hp : 0 < √(n:ℝ) := by positivity
  rw [clipped,large,mul_min_of_nonneg _ _ hp.le,mul_div_cancel₀ _ hp.ne',mul_one]
  rcases le_total (H p ^ 2) (√(n:ℝ)) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]

omit [MeasurableSpace α] in
theorem split_sum (hn : 0 < n) (H : α × α → ℝ) (X : Fin n → α) :
    squares H X = √(n:ℝ) * Sums.pairSum (clipped n H) X + Sums.pairSum (large n H) X := by
  unfold squares Sums.pairSum
  rw [pairs_mul,← Sums.pairs_add]
  exact pairs_agree fun _ _ _ => split_square hn H _

theorem remainder_mean
    (hh : Expected (μ.prod μ) (fun z => H z ^ 2) 1) (n : ℕ) :
    Expected (law μ n) (Sums.pairSum (large n H)) (n^2 * pairTail μ n H) := by
  have hi : Integrable (large n H) (μ.prod μ) := by
    exact (hh.integrable.sub (integrable_const _)).sup (integrable_zero _ _ _)
  have hs (e : Fin n × Fin n) (he : e ∈ edges n) :
      Expected (law μ n) (fun X => large n H (X e.1,X e.2)) (pairTail μ n H) :=
    ⟨(pair_law (mem_edges.mp he).ne μ).integrable_comp_of_integrable hi,
      (pull_integral (pair_law (mem_edges.mp he).ne μ) hi).le⟩
  have ht : 0 ≤ pairTail μ n H := integral_nonneg fun _ => le_max_right _ _
  rw [show Sums.pairSum (n := n) (large n H) =
      (fun X => ∑ e ∈ edges n, large n H (X e.1,X e.2)) from
    funext (fun X => (sum_edges (fun i j => large n H (X i,X j))).symm)]
  refine (Expected.sum (edges n) hs).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound n) ht

theorem cost_le (n : ℕ) (hu : 0 ≤ y)
    (he : x ≤ √(n:ℝ) * (n * (z+w)) + y) :
    max (x - 32*(n:ℝ)^2) 0 ≤
      (√(n:ℝ) * n) * (max (z-8*√(n:ℝ)) 0 + max (w-8*√(n:ℝ)) 0) + y := by
  have hp : 0 ≤ √(n:ℝ) * n := by positivity
  refine max_le ?_ (add_nonneg (mul_nonneg hp (add_nonneg (le_max_right _ _)
    (le_max_right _ _))) hu)
  have h := mul_le_mul_of_nonneg_left (add_le_add (le_max_left (z-8*√(n:ℝ)) 0)
    (le_max_left (w-8*√(n:ℝ)) 0)) hp
  have hs := congrArg (fun t : ℝ => t * n) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n))
  dsimp at hs
  linarith only [h,he,hs,sq_nonneg (n:ℝ)]

theorem overflow_le (hc : Centered μ H) (hn : 2 ≤ n) (X : Fin n → α) :
    overflow H X ≤ (√(n:ℝ) * n) *
      (max (|stat n (noise μ n H) X|-8*√(n:ℝ)) 0 +
       max ((∑ i, drift μ n H (X i))-8*√(n:ℝ)) 0) + Sums.pairSum (large n H) X := by
  refine cost_le n ?_ ?_
  · simp only [Sums.pairSum,← sum_edges]
    exact sum_nonneg fun _ _ => le_max_right _ _
  rw [split_sum (by omega) H X]
  exact add_le_add (mul_le_mul_of_nonneg_left (clipped_sum hc hn X) (by positivity)) le_rfl

end Continuation.Fluctuation.Restart.Sample
end FengWangKac.Boltzmann
