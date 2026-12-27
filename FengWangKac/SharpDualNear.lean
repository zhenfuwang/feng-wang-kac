import FengWangKac.SharpDualGaussian
import FengWangKac.SharpGhostSample

/-!
# Short-distance pair tests and the cutoff ball
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

open Metric
variable {N r : ℕ} {l H : ℝ} {f : Velocity → ℝ}

def near (N : ℕ) (v w : Velocity) :=
  if N * ‖v-w‖^2 < 1 then (bracket v + bracket w)^3 else 0

theorem near_nonneg (N : ℕ) (v w : Velocity) : 0 ≤ near N v w := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  unfold near
  split <;> positivity

theorem near_swap (N : ℕ) (v w : Velocity) : near N v w = near N w v := by
  rw [near,near,add_comm,norm_sub_rev]

theorem near_measurable (N : ℕ) :
    Measurable (fun z : Velocity × Velocity => near N z.1 z.2) := by
  unfold near bracket
  refine Measurable.ite (measurableSet_lt ?_ measurable_const) ?_ measurable_const <;>
    fun_prop

theorem near_distance (hN : 0 < N) (hd : N * ‖v-w‖^2 < 1) :
    ‖v-w‖ ≤ (N:ℝ)^(-(1/2):ℝ) := by
  have hn : 0 < (N:ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [← rpow_natCast ((N:ℝ)^(-(1/2):ℝ)),← rpow_mul hn.le,
    show (-(1/2):ℝ)*(↑(2:ℕ)) = -1 by norm_num,rpow_neg_one]
  rw [← one_div,le_div_iff₀ hn,mul_comm]
  exact hd.le

theorem near_bound (hN : 0 < N) (v w : Velocity) :
    near N v w ≤ 27 * bracket w ^ 3 := by
  have hp := bracket_pos v
  have hq := bracket_pos w
  unfold near
  split
  next hd =>
    have he := (near_distance hN hd).trans (Real.rpow_le_one_of_one_le_of_nonpos
      (show 1 ≤ (N:ℝ) by exact_mod_cast hN) (by norm_num))
    have hh : bracket v + bracket w ≤ 3 * bracket w := by
      linarith [bracket_le_dist_add v w,bracket_ge_one w]
    exact (pow_le_pow_left₀ (by positivity) hh 3).trans_eq (by ring)
  positivity

theorem near_test (hN : 0 < N) (v : Velocity) : Test (near N v) := by
  constructor
  · change Measurable (fun w : Velocity => near N v w)
    unfold near bracket
    refine Measurable.ite (measurableSet_lt ?_ measurable_const) ?_ measurable_const <;>
      fun_prop
  refine ⟨27 * bracket v ^ 3,fun w => ?_⟩
  exact (abs_of_nonneg (near_nonneg N v w)).trans_le
    ((near_swap N v w).trans_le (near_bound hN w v))

end FengWangKac.Sharp.DualFlux
