import FengWangKac.SharpGhostMoment

/-!
# Exchange of two samples with a common auxiliary variable

The variance scale W depends only on each primary coordinate. The
summands may also depend jointly on a separate random input.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : β → Fin n → α → E} {W : Fin n → α → ℝ}

def scaleSum (W : Fin n → α → ℝ) (X : Fin n → α) := ∑ i, W i (X i)

omit [MeasurableSpace α] in
theorem scale_identity (W : Fin n → α → ℝ) (X Y : Fin n → α) (s : Mask n) :
    scaleSum W (mix s X Y) + scaleSum W (mix s Y X) = scaleSum W X + scaleSum W Y := by
  unfold scaleSum
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [mix,hi,add_comm]

def Sample (ν : Measure β) (U : β → Fin n → α → E)
    (W : Fin n → α → ℝ) (r : ℕ) (X : Fin n → α) : Prop :=
  ∀ i, Moment ν r (fun t => ‖U t i (X i)‖^2) (W i (X i))

omit [MeasurableSpace α] [InnerProductSpace ℝ E] in
theorem Sample.cost {X : Fin n → α} (hx : Sample ν U W r X) (hr : 0 < r) :
    Moment ν r (fun t => weight (U t) X) (scaleSum W X) :=
  Moment.sum univ hr hx

def symCost (r : ℕ) := signConstant r * 2^r

theorem symCost_pos (r : ℕ) : 0 < symCost r :=
  mul_pos (signConstant_pos r) (by positivity)

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem signed_difference (U : β → Fin n → α → E) (X Y : Fin n → α) (t : β) (r : ℕ) :
    (∑ s, (‖value (U t) (mix s X Y) - value (U t) (mix s Y X)‖^2)^r) ≤
      count n * symCost r * (weight (U t) X + weight (U t) Y)^r := by
  simp only [sign_identity]
  have h := sign_moment (fun i => U t i (X i) - U t i (Y i)) r univ
  refine h.trans ?_
  unfold symCost
  rw [← mul_assoc (count n),mul_assoc _ ((2:ℝ)^r),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (difference_weight _ _ _) _)
    (mul_pos (count_pos n) (signConstant_pos r)).le

end FengWangKac.Sharp.Ghost
