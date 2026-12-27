import FengWangKac.BoltzmannDimerCell

/-! # Loss inside the heavy cells and damping outside them -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

namespace Cells

variable [IsProbabilityMeasure μ] (P : D.Cells μ δ ι)

theorem sum_cells (hf : Test f) :
    (∑ i, ∫ y in P.cell i, f y ∂μ) =
      ∫ y, if 1/2 < D.row μ y then f y else 0 ∂μ := by
  classical
  have ht (i : ι) := (hf.integ μ).indicator (P.cell_meas i)
  simp_rw [← integral_indicator (P.cell_meas _)]
  rw [← integral_finset_sum _ (fun i _ => ht i)]
  apply integral_congr_ae
  filter_upwards with y
  rw [sum_eq_single_of_mem (P.label y) (Finset.mem_univ _)]
  · simp [cell,Set.indicator]
  intro i _ hi
  exact Set.indicator_of_notMem (fun h => hi (Eq.symm h.2)) _

theorem row_cost (h : D.RowBound μ) (hu : δ ≤ 1) (hf : Test f) :
    (∫ x, D.row μ x * (f x)^2 ∂μ) ≤ (1-δ/2) * (∫ x, f x ^ 2 ∂μ) +
      δ/2 * ∑ i, ∫ x in P.cell i, f x ^ 2 ∂μ := by
  have hm : MeasurableSet {x | 1/2 < D.row μ x} :=
    measurableSet_lt measurable_const (D.row_test' μ).meas
  have ht := (hf.pow 2).integ μ
  have hi : Integrable (fun y => if 1/2 < D.row μ y then f y ^ 2 else 0) μ := by
    simpa only [Set.indicator,Set.mem_setOf_eq] using ht.indicator hm
  rw [P.sum_cells (hf.pow 2),← integral_const_mul,← integral_const_mul,
    ← integral_add (ht.const_mul _) (hi.const_mul _)]
  refine integral_mono (((D.row_test' μ).mul (hf.pow 2)).integ μ)
    ((ht.const_mul _).add'' (hi.const_mul _)) fun x => ?_
  dsimp only
  split
  · linarith only [mul_le_mul_of_nonneg_right (h.row_le x) (sq_nonneg (f x))]
  next he =>
    rw [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu,he]) (sq_nonneg _)

theorem loss (h : D.RowBound μ) (hd : 0 ≤ δ) (hf : Test f) (hp : ∀ y, 0 ≤ f y)
    (hi : (∫ y, f y ∂μ) ≤ 1) :
    δ/2 * ∑ i, defect μ (P.cell i) f ≤
      (∫ x, D.row μ x * (f x)^2 ∂μ) - ∫ x, D.act μ f x ^ 2 ∂μ := by
  choose L ht he hl using P.minorant hd hf hp hi
  rw [Finset.mul_sum,← D.integral_act μ (hf.pow 2),
    ← integral_sub ((D.act_test μ (hf.pow 2)).integ μ) (((D.act_test μ hf).pow 2).integ μ)]
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [← integral_finset_sum _ (fun i _ => (ht i).integ μ)]
  refine integral_mono ((Test.sum _ ht).integ μ)
    (((D.act_test μ (hf.pow 2)).sub ((D.act_test μ hf).pow 2)).integ μ) fun x => ?_
  let c := D.act μ f x
  have hk := (D.row_test x).mul ((hf.sub (Test.const c)).pow 2)
  refine (sum_le_sum fun i _ => hl i x c).trans (le_trans ?_ (h.variance hf x))
  rw [P.sum_cells hk]
  have hm : MeasurableSet {y | 1/2 < D.row μ y} :=
    measurableSet_lt measurable_const (D.row_test' μ).meas
  have hi' := setIntegral_le_integral (s := {y | 1/2 < D.row μ y})
    (hk.integ μ) (ae_of_all μ (fun y => mul_nonneg (D.nonneg _) (sq_nonneg _)))
  rw [← integral_indicator hm] at hi'
  simpa only [Set.indicator,Set.mem_setOf_eq] using hi'

end Cells

end Dimer

end Matching

end FengWangKac.Boltzmann
