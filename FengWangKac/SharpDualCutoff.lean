import FengWangKac.SharpDualSingular
import FengWangKac.FluxEnvelope
import FengWangKac.SharpRosenthalTest

/-!
# The far-field cutoff and its one-sided majorants
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

variable {N : ℕ} {a : ℝ}

def far (N : ℕ) (v w : Velocity) :=
  if 1 ≤ N * ‖v-w‖^2 then singular v w else 0

theorem far_nonneg (N : ℕ) (v w : Velocity) : 0 ≤ far N v w := by
  unfold far
  split
  · exact singular_nonneg _ _
  · exact le_rfl

theorem far_swap (N : ℕ) (v w : Velocity) : far N v w = far N w v := by
  rw [far,far,singular_swap,norm_sub_rev]

theorem far_measurable (N : ℕ) :
    Measurable (fun z : Velocity × Velocity => far N z.1 z.2) := by
  unfold far singular bracket
  refine Measurable.ite (measurableSet_le measurable_const ?_) ?_ measurable_const <;>
    fun_prop

theorem singular_small (hd : ‖v-w‖ ≤ 1) :
    singular v w ≤ 9 * bracket w ^ 6 / ‖v-w‖^2 := by
  have hp := bracket_pos v
  have hq := bracket_pos w
  have he : bracket v + bracket w ≤ 3*bracket w := by
    linarith [bracket_le_dist_add v w,bracket_ge_one w]
  exact div_le_div_of_nonneg_right ((mul_le_mul
    (pow_le_pow_left₀ (by positivity) he 2)
    (pow_le_pow_left₀ (by positivity) (min_le_right (bracket v) (bracket w)) 4)
    (by positivity) (by positivity)).trans_eq (by ring)) (sq_nonneg _)

theorem singular_large (hd : 1 ≤ ‖v-w‖) : singular v w ≤ 9 * bracket w ^ 6 := by
  have hp := bracket_pos v
  have hq := bracket_pos w
  have he : bracket v + bracket w ≤ 3*bracket w * ‖v-w‖ := by
    nlinarith [bracket_le_dist_add v w,bracket_ge_one w]
  unfold singular
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le hd) 2)]
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) he 2)
    (pow_le_pow_left₀ (by positivity) (min_le_right (bracket v) (bracket w)) 4)
    (by positivity) (by positivity)).trans_eq (by ring)

theorem far_bound (hN : 0 < N) (v w : Velocity) :
    far N v w ≤ 9 * N * bracket w ^ 6 := by
  unfold far
  split
  next ht =>
    rcases le_total ‖v-w‖ 1 with hd|hd
    · refine (singular_small hd).trans ?_
      have hz : 0 < ‖v-w‖^2 := pos_of_mul_pos_right (zero_lt_one.trans_le ht)
        (Nat.cast_nonneg N)
      rw [div_le_iff₀ hz]
      exact (le_mul_of_one_le_right (by positivity : 0 ≤ 9 * bracket w ^ 6) ht).trans_eq
        (by ring)
    exact (singular_large hd).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
        (by exact_mod_cast hN)) (by positivity))
  positivity

theorem far_test (hN : 0 < N) (v : Velocity) : Test (far N v) := by
  constructor
  · change Measurable (fun w : Velocity => far N v w)
    unfold far singular bracket
    refine Measurable.ite (measurableSet_le measurable_const ?_) ?_ measurable_const <;>
      fun_prop
  refine ⟨9 * (N:ℝ) * bracket v ^ 6,fun w => ?_⟩
  exact (abs_of_nonneg (far_nonneg N v w)).trans_le
    ((far_swap N v w).trans_le (far_bound hN w v))

end FengWangKac.Sharp.DualFlux
