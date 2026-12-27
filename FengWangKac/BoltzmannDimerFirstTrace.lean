import FengWangKac.BoltzmannDimerColumn

/-! # A bound for the first cycle using the same grid as the longer cycles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

theorem integral_compartments (μ : Measure Velocity) [IsProbabilityMeasure μ]
    (hf : Test f) (R L : ℝ) :
    (∫ y in {v : Velocity | ‖v‖ ≤ R}, f y ∂μ) =
      ∑ b : Mesh R (scale L 0), ∫ y in compartment R L b, f y ∂μ := by
  classical
  have hm : MeasurableSet {v : Velocity | ‖v‖ ≤ R} :=
    measurableSet_le measurable_norm measurable_const
  rw [← integral_indicator hm]
  simp_rw [← integral_indicator (compartment_meas R L _)]
  rw [← integral_finset_sum _ (fun b _ => (hf.integ μ).indicator (compartment_meas R L b))]
  apply integral_congr_ae
  filter_upwards with y
  rw [sum_eq_single_of_mem (grid R (scale L 0) y) (Finset.mem_univ _)]
  · simp [compartment,Set.indicator]
  intro i _ hi
  exact Set.indicator_of_notMem (fun h => hi h.2.symm) _

def firstCost (R L : ℝ) := (8 + gridCost R L) * exp (1/2) + 1

def traceCost (R L : ℝ) := 2*(16 * exp 1 * firstCost R L + gridCost R L)

namespace Geometry

variable [IsProbabilityMeasure μ] (hg : D.Geometry R L)
include hg

theorem outer_column (h : D.RowBound μ) :
    (∫ y in {v : Velocity | ‖v‖ ≤ R}ᶜ, D.columnSquare μ y ∂μ) ≤ 1 := by
  have hm : MeasurableSet {v : Velocity | ‖v‖ ≤ R} :=
    measurableSet_le measurable_norm measurable_const
  refine (setIntegral_mono_on ((D.columnSquare_test μ).integ μ).integrableOn
    (integrable_const (1:ℝ)) hm.compl (fun y hy =>
      h.square_le zero_le_one (fun x => (hg.outside x y (lt_of_not_ge hy)).trans (by norm_num)))).trans ?_
  exact (setIntegral_le_integral (integrable_const 1) (ae_of_all _ fun _ => zero_le_one)).trans_eq
    (by simp)

theorem first_bound (h : D.RowBound μ) : D.cycle μ 0 ≤ firstCost R L := by
  have hm : MeasurableSet {v : Velocity | ‖v‖ ≤ R} :=
    measurableSet_le measurable_norm measurable_const
  rw [first_cycle,← integral_add_compl hm ((D.columnSquare_test μ).integ μ),
    integral_compartments μ (D.columnSquare_test μ) R L,firstCost]
  refine add_le_add ((sum_le_sum fun b _ => hg.column_integral h b).trans ?_) (hg.outer_column h)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [level] using mesh_card hg.radius.le hg.slope.le 0)
    (exp_pos _).le

theorem cycles_bound (h : D.RowBound μ) (n : ℕ) :
    D.penalty μ n ≤ 8 * log ((n:ℝ)+1) + traceCost R L := by
  refine (hg.trace_bound h n).trans (add_le_add (le_refl _) ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hg.first_bound h) (by positivity)) le_rfl) (by positivity)

theorem moment_bound (h : D.RowBound μ) (hN : 0 < N)
    (ht : (∫ x, D.single x ∂μ) ≤ 1 - τ) :
    (∫ X, (D.reference τ X)^2 ∂law μ N) ≤ exp (9 * level N + traceCost R L) := by
  refine (h.second_moment hN ht).trans (exp_le_exp.mpr ?_)
  have hl := log_le_log (by positivity : (0:ℝ) < N) (by linarith : (N:ℝ) ≤ N+1)
  unfold level
  linarith only [hl,hg.cycles_bound h N]

end Geometry

end Dimer

end Matching

end FengWangKac.Boltzmann
