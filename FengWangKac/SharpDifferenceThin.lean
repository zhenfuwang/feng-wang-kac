import FengWangKac.SharpDifferenceGood

/-! # Paying for low density with an inverse fourth root -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

def thin (s : Velocity → ℝ) (N C : ℝ) (v : Velocity) := 18*C^2 / N^2 * (root s 1 v)⁻¹

theorem thin_nonneg (s : Velocity → ℝ) (N C : ℝ) (v : Velocity) : 0 ≤ thin s N C v := by
  have hr := root_pos s 1 v
  unfold thin
  positivity

theorem bad_scale (a : Scale q N h X C) (hv : ¬Good s q X v) :
    X^2 * h⁻¹^2 * N^2 * (root s q v)⁻¹^2 ≤ (root s 1 v)⁻¹ := by
  have ht : X ≤ (root s q v)⁻¹ :=
    by rw [← one_div,le_div_iff₀ (root_pos _ _ _)]; exact (not_le.mp hv).le
  have hh := a.small
  have hx := a.x_pos
  have hn := a.n_pos
  have hr := root_pos s q v
  have hb : X^2 * h⁻¹^2 * N^2 ≤ (root s q v)⁻¹^(q-2) := by
    calc
      _ ≤ X^2 * N^2 * N^2 := by gcongr; exact a.inv
      _ = X^2 * N^4 := by ring
      _ ≤ _ := a.slack_two.trans (pow_le_pow_left₀ hx.le ht _)
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq ?_
  rw [← pow_add,Nat.sub_add_cancel (le_trans (by decide) a.order),inv_pow,root_pow _ a.q_pos]

theorem thin_cost (a : Scale q N h X C) (hv : ¬Good s q X v) :
    18 * (C * X / h / root s q v)^2 ≤ thin s N C v := by
  have hn := a.n_pos
  have hh := a.small
  have hr := root_pos s q v
  have he := mul_le_mul_of_nonneg_left (bad_scale a hv) (by positivity : 0 ≤ 18*C^2 / N^2)
  refine le_trans (le_of_eq ?_) he
  field_simp

theorem thin_derivative (a : Scale q N h X C) (hv : ¬Good s q X v) :
    9 * (C * X / h^2 / (root s q v / 2)) ≤ thin s N C v := by
  have hh := a.small
  have hx := a.x_pos
  have hc := a.c_pos
  have hr := root_pos s q v
  have he : root s q v ≤ C * X :=
    ((le_mul_of_one_le_left hr.le a.growth).trans (not_le.mp hv).le).trans
      (one_le_mul_of_one_le_of_one_le a.constant a.growth)
  apply le_trans _ (thin_cost a hv)
  field_simp
  linarith only [he]

end FengWangKac.Sharp.Difference
