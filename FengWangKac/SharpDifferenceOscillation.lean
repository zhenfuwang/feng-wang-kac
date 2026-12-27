import FengWangKac.SharpDifferenceAverage

/-! # Oscillation of lower derivatives around a common average -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}

theorem scalar_difference (hu : ContDiff ℝ ∞ u) (ha : 0 ≤ A)
    (hd : ∀ x ∈ closedBall v R, ∀ i, |partialD [i] u x| ≤ A)
    (hz : z ∈ closedBall v R) (hw : w ∈ closedBall v R) :
    |u z - u w| ≤ 3*A*‖z-w‖ := by
  have h (x : Velocity) (hx : x ∈ closedBall v R) :
      ‖fderiv ℝ u x‖ ≤ 3*A := operator_bound ha (hd x hx)
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall v R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hu.differentiable (by simp) x) h hw hz

theorem vector_difference (hφ : ContDiff ℝ ∞ φ) (ha : 0 ≤ A)
    (hd : ∀ x ∈ closedBall v R, ∀ i j, |partialD [j] (fun y => φ y i) x| ≤ A)
    (hw : w ∈ closedBall v R) :
    ‖φ v - φ w‖ ≤ 9*A*‖v-w‖ := by
  have hR := (dist_nonneg (x := w) (y := v)).trans (mem_closedBall.mp hw)
  refine (components (A := 3*A*‖v-w‖) (p := φ v - φ w) ?_).trans_eq (by ring)
  intro i
  exact scalar_difference (component hφ i) ha (fun x hx => hd x hx i)
    (mem_closedBall_self hR) hw

theorem local_oscillation (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (hA : 0 ≤ A)
    (hd : ∀ x ∈ closedBall v R, ∀ i, |partialD [i] u x| ≤ A)
    (hz : z ∈ closedBall v R) :
    |u z| ≤ 3*A*(R+R) + |Sharp.smooth R u v| := by
  have ht : ‖Sharp.smooth R u v - u z‖ ≤ 3*A*(R+R) := by
    apply smooth_dist_le hu.continuous
    intro y hy
    have he := shift_mem hR v hy
    rw [Real.norm_eq_abs]
    refine (scalar_difference hu hA hd he hz).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← dist_eq_norm]
    exact (dist_triangle _ v _).trans (add_le_add (mem_closedBall.mp he)
      ((dist_comm v z).trans_le (mem_closedBall.mp hz)))
  rw [Real.norm_eq_abs,abs_sub_comm] at ht
  have he := abs_add_le (u z - Sharp.smooth R u v) (Sharp.smooth R u v)
  rw [sub_add_cancel] at he
  exact he.trans (add_le_add_right ht _)

theorem descend (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (hA : 0 ≤ A) (I : Word)
    (hd : ∀ i x, x ∈ closedBall v R → R^(I.length+1) * |partialD (i::I) u x| ≤ A)
    (hz : z ∈ closedBall v R) :
    R^I.length * |partialD I u z| ≤
      6*A + R^I.length * |Sharp.smooth R (partialD I u) v| := by
  have ht := local_oscillation (HigherBernstein.smooth hu I) hR
    (div_nonneg hA (pow_pos hR (I.length+1)).le)
    (fun x hx i => (le_div_iff₀ (by positivity)).mpr
      ((mul_comm _ _).trans_le (hd i x hx))) hz
  refine (mul_le_mul_of_nonneg_left ht (pow_pos hR I.length).le).trans_eq ?_
  rw [mul_add,pow_succ]
  congr 1
  field_simp
  ring

end FengWangKac.Sharp.Difference
