import FengWangKac.SharpDifferenceScale

/-! # Density comparison and the Taylor remainder on a ball of sufficient density -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

def Good (s : Velocity → ℝ) (q : ℕ) (X : ℝ) (v : Velocity) := 1 ≤ X * root s q v

theorem root_lower (b : Control s φ q h X C)
    (hw : C * X / h * ‖v-w‖ ≤ root s q v / 2) :
    root s q v ≤ 2 * root s q w := by
  have ht := (le_abs_self _).trans ((b.lip v w).trans hw)
  linarith

theorem good_root (a : Scale q N h X C) (b : Control s φ q h X C)
    (hv : Good s q X v) (hw : w ∈ closedBall v (radius h X)) :
    root s q v ≤ 2 * root s q w := by
  have hx := a.x_pos
  have hc := a.c_pos
  have hh := a.small
  apply root_lower b
  have he : ‖v-w‖ ≤ radius h X := by rw [← dist_eq_norm,dist_comm]; exact mem_closedBall.mp hw
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [radius]
  unfold Good at hv
  have hu := a.threshold.trans (le_mul_of_one_le_right (sq_nonneg X) hv)
  field_simp
  linarith only [hu]

theorem good_density (a : Scale q N h X C) (b : Control s φ q h X C)
    (hv : Good s q X v) (hw : w ∈ closedBall v (radius h X)) :
    s v ≤ (2^q)^4 * s w := by
  have he := pow_le_pow_left₀ (root_pos s q v).le (good_root a b hv hw) q
  rw [root_pow _ a.q_pos,mul_pow,root_pow _ a.q_pos] at he
  have hu := pow_le_pow_left₀ (root_pos s 1 v).le he 4
  rw [root_fourth b.pos,mul_pow,root_fourth b.pos] at hu
  exact hu

theorem Scale.remainder (a : Scale q N h X C) :
    radius h X ^ q * (C * X / h^(q+1) * (2*X)) ≤ 2*C / N^2 := by
  have hx := a.x_pos
  have hc := a.c_pos
  have hh := a.small
  have hn := a.n_pos
  have ht : X^2 * h⁻¹ * N^2 ≤ (X^4)^q := by
    rw [← pow_mul]
    calc
      _ ≤ X^2 * N * N^2 := by gcongr; exact a.inv
      _ = X^2 * N^3 := by ring
      _ ≤ X^2 * N^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.count (by decide))
        (sq_nonneg _)
      _ ≤ _ := a.slack_two.trans (pow_le_pow_right₀ a.growth (by omega))
  rw [radius,div_pow,pow_succ]
  field_simp at ht ⊢
  rw [pow_succ h q]
  linarith only [mul_le_mul_of_nonneg_right ht (pow_pos hh q).le]

theorem good_top (a : Scale q N h X C) (b : Control s φ q h X C)
    (hv : Good s q X v) (i : Fin 3) :
    Top (fun x => φ x i) v (radius h X) (2*C/N^2) q := by
  have hx := a.x_pos
  have hc := a.c_pos
  have hh := a.small
  have hr := a.r_pos
  intro J hJ w hw
  have he := good_root a b hv hw
  have hk : (root s q w)⁻¹ ≤ 2*X := by
    rw [inv_le_iff_one_le_mul₀ (root_pos _ _ _)]
    exact (show 1 ≤ X*root s q v from hv).trans
      ((mul_le_mul_of_nonneg_left he hx.le).trans_eq (by ring))
  apply le_trans _ a.remainder
  refine mul_le_mul_of_nonneg_left ((b.top w J hJ i).trans ?_) (by positivity)
  rw [div_eq_mul_inv _ (root s q w)]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

end FengWangKac.Sharp.Difference
