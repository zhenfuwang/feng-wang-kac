import FengWangKac.SharpDifferenceThin

/-! # Differences when both endpoints have low density -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

theorem sparse_close (a : Scale q N h X C) (b : Control s φ q h X C)
    (hv : ¬Good s q X v) (hw : C * X / h * ‖v-w‖ ≤ root s q v / 2) :
    ‖φ v - φ w‖ ≤ ‖v-w‖ * thin s N C v := by
  have hx := a.x_pos
  have hh := a.small
  have hc := a.c_pos
  have hr := root_pos s q v
  rw [mul_comm]
  have hw' : w ∈ closedBall v ‖v-w‖ := by rw [mem_closedBall,dist_comm,dist_eq_norm]
  refine (vector_difference b.reg
    (by positivity : 0 ≤ C*X/h^2/(root s q v/2)) ?_ hw').trans
      (mul_le_mul_of_nonneg_right (thin_derivative a hv) (norm_nonneg _))
  intro x h i j
  have he : ‖v-x‖ ≤ ‖v-w‖ := by rw [← dist_eq_norm,dist_comm]; exact mem_closedBall.mp h
  have ht := root_lower b ((mul_le_mul_of_nonneg_left he (by positivity)).trans hw)
  exact (b.der x i j).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith only [ht]))

theorem sparse_far (a : Scale q N h X C) (b : Control s φ q h X C)
    (hv : ¬Good s q X v) (hw : root s q v / 2 ≤ C * X / h * ‖v-w‖) :
    ‖φ v‖ ≤ ‖v-w‖ * thin s N C v := by
  have hx := a.x_pos
  have hh := a.small
  have hc := a.c_pos
  have hr := root_pos s q v
  refine (b.val v).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (thin_cost a hv) (norm_nonneg _)))
  field_simp at hw ⊢
  linarith only [hw,mul_pos hh hr]

theorem sparse (a : Scale q N h X C) (b : Control s φ q h X C)
    (hv : ¬Good s q X v) (hw : ¬Good s q X w) :
    ‖φ v - φ w‖ ≤ ‖v-w‖ * (thin s N C v + thin s N C w) := by
  rcases le_total (C * X / h * ‖v-w‖) (root s q v / 2) with h₁|h₁
  · exact (sparse_close a b hv h₁).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (thin_nonneg _ _ _ _)) (norm_nonneg _))
  rcases le_total (C * X / h * ‖w-v‖) (root s q w / 2) with h₂|h₂
  · rw [norm_sub_rev,norm_sub_rev v]
    exact (sparse_close a b hw h₂).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (thin_nonneg _ _ _ _)) (norm_nonneg _))
  have ht := sparse_far a b hw h₂
  rw [norm_sub_rev w v] at ht
  rw [mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (sparse_far a b hv h₁) ht)

end FengWangKac.Sharp.Difference
