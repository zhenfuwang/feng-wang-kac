import FengWangKac.SharpPairRow
import FengWangKac.SharpLocalWeighted
import FengWangKac.SharpLocalCount

/-!
# Scalar costs for the negative logarithm on exceptional pairs

For a configuration with Z exceptional labels, replace the product
of Z and the negative logarithm by the sum of a square and Z². Only
exceptional labels pay this price, giving the third moment of Z.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace FengWangKac.Sharp.Pair
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {a : α → ℝ} {b : α × α → ℝ} {r : (Fin m → α) → ℝ} {u A : ℝ}

def tailSquare (a : α → ℝ) :=
  (bad a).indicator (fun x => (minusLog (a x))^2)

def tailPair (a : α → ℝ) :=
  (bad a ×ˢ bad a).indicator (fun z => minusLog (a z.2))

def pairSum (a : α → ℝ) (X : Fin m → α) :=
  ∑ i, ∑ j ∈ univ.erase i, tailPair a (X i, X j)

theorem bad_measurable (ha : Measurable a) : MeasurableSet (bad a) :=
  (ha measurableSet_Icc).compl

theorem tailSquare_measurable (ha : Measurable a) : Measurable (tailSquare a) :=
  ((measurable_const.max ha.log.neg).pow_const _).indicator (bad_measurable ha)

theorem tailPair_measurable (ha : Measurable a) : Measurable (tailPair a) :=
  (measurable_const.max (ha.comp measurable_snd).log.neg).indicator
    ((bad_measurable ha).prod (bad_measurable ha))

omit [MeasurableSpace α] in
theorem tailSquare_nonneg (a : α → ℝ) (x : α) : 0 ≤ tailSquare a x :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

omit [MeasurableSpace α] in
theorem tailPair_nonneg (a : α → ℝ) (z : α × α) : 0 ≤ tailPair a z :=
  Set.indicator_nonneg (fun _ _ => le_max_left _ _) _

omit [MeasurableSpace α] in
theorem tailPair_le (a : α → ℝ) (x y : α) : tailPair a (x,y) ≤ 1 + tailSquare a y := by
  by_cases h : (x,y) ∈ bad a ×ˢ bad a
  · rw [tailPair,Set.indicator_of_mem h,tailSquare,Set.indicator_of_mem h.2]
    exact by nlinarith [sq_nonneg (minusLog (a y) - 1)]
  rw [tailPair,Set.indicator_of_notMem h]
  exact add_nonneg zero_le_one (tailSquare_nonneg _ _)

omit [MeasurableSpace α] in
theorem tail_product (a : α → ℝ) (x y : α) :
    tailPair a (x,y) = (bad a).indicator (fun _ => (1:ℝ)) x *
      (bad a).indicator (fun z => minusLog (a z)) y := by
  by_cases hx : x ∈ bad a <;> by_cases hy : y ∈ bad a <;>
    simp [tailPair,Set.indicator,hx,hy]

omit [MeasurableSpace α] in
theorem pairSum_le (a : α → ℝ) (X : Fin m → α) :
    2 * pairSum a X ≤ countTest (bad a) X ^ 3 + ∑ j, tailSquare a (X j) := by
  let B := bad a
  let Z := countTest B X
  let L := B.indicator (fun z => minusLog (a z))
  have h : pairSum a X ≤ Z * ∑ j, L (X j) := by
    unfold pairSum
    have h₁ (i) := sum_le_sum_of_subset_of_nonneg
      (erase_subset i (univ : Finset (Fin m)))
      (f := fun j => tailPair a (X i,X j)) (fun j _ _ => tailPair_nonneg _ _)
    refine (sum_le_sum (fun i _ => h₁ i)).trans_eq ?_
    simp_rw [tail_product,← mul_sum,← sum_mul]
    rfl
  have H : 2 * (Z * ∑ j, L (X j)) ≤ Z * Z^2 + ∑ j, tailSquare a (X j) := by
    rw [mul_sum,mul_sum]
    conv_rhs =>
      lhs
      lhs
      unfold Z countTest
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hx : X j ∈ B
    · rw [show L (X j) = minusLog (a (X j)) from Set.indicator_of_mem hx _,
        Set.indicator_of_mem hx,tailSquare,Set.indicator_of_mem hx,one_mul]
      linarith only [sq_nonneg (Z - minusLog (a (X j)))]
    rw [show L (X j) = 0 from Set.indicator_of_notMem hx _,
      Set.indicator_of_notMem hx,tailSquare,Set.indicator_of_notMem hx]
    simp
  rw [show countTest (bad a) X ^ 3 = Z * Z^2 by change Z^3 = _; ring]
  linarith only [h,H]

end FengWangKac.Sharp.Pair
