import FengWangKac.SharpDualCoulomb

/-!
# The far-field two-velocity envelope

The two tangential projections have the same radial component along
either velocity. This leaves the fourth power of the smaller bracket.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}


theorem projection_bound (hu : u = v ∨ u = w) (p : Velocity) :
    ‖v-w‖^2 * ‖coulomb (v-w) p‖^2 ≤
      metricSq u p * (bracket u * (min (bracket v) (bracket w))^2) := by
  by_cases hz : coulomb (v-w) p = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (metricSq_nonneg _ _) (mul_nonneg (bracket_pos _).le (sq_nonneg _))
  have he := (dual_cauchy u p (coulomb (v-w) p)).trans
    (mul_le_mul_of_nonneg_left (projection_dual hu p) (metricSq_nonneg _ _))
  rw [coulomb_energy] at he
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hz) 2)
  convert he using 1 <;> ring

def singular (v w : Velocity) :=
  (bracket v + bracket w)^2 * (min (bracket v) (bracket w))^4 / ‖v-w‖^2

theorem singular_nonneg (v w : Velocity) : 0 ≤ singular v w := by
  unfold singular
  positivity

theorem singular_swap (v w : Velocity) : singular v w = singular w v := by
  rw [singular,singular,add_comm,min_comm,norm_sub_rev]

theorem coulomb_dual (hu : u = v ∨ u = w) (p : Velocity) :
    dualSq v (coulomb (v-w) p) ≤ metricSq u p * singular v w := by
  by_cases hz : v = w
  · simp [hz,singular,dualSq]
  have hv := bracket_pos v
  have hw := bracket_pos w
  have ht : bracket v * bracket u ≤ (bracket v + bracket w)^2 := by
    rw [sq]
    refine mul_le_mul (le_add_of_nonneg_right hw.le) ?_ (bracket_pos _).le (by positivity)
    rcases hu with rfl|rfl <;> linarith
  let t := min (bracket v) (bracket w)
  let z := coulomb (v-w) p
  unfold singular
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) _)]
  calc
    _ ≤ (bracket v * t^2 * ‖z‖^2) * ‖v-w‖^2 :=
      mul_le_mul_of_nonneg_right (projection_dual (.inl rfl) p) (sq_nonneg _)
    _ = bracket v * t^2 * (‖v-w‖^2 * ‖z‖^2) := by ring
    _ ≤ bracket v * t^2 * (metricSq u p * (bracket u * t^2)) :=
      mul_le_mul_of_nonneg_left (projection_bound hu p) (mul_nonneg hv.le (sq_nonneg _))
    _ = metricSq u p * (bracket v * bracket u * t^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t^4)) (metricSq_nonneg _ _)

end FengWangKac.Sharp.DualFlux
