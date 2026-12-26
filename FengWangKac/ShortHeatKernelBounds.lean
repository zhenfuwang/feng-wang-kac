import FengWangKac.ShortHeatKernel

/-!
# A common majorant for the heat kernel derivatives

Both spatial derivatives, the time derivative, and the pointwise
Fisher integrand of the kernel are bounded by a constant times the
heat kernel at twice the time on any interval bounded away from zero.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace

namespace FengWangKac.ShortHeat

variable {s a : ℝ}

def major (s : ℝ) (z : Velocity) := kernel s z * (1 + 3/(2*s) + ‖score s z‖^2)
def factor (a : ℝ) := spread * (1 + 4/a)

theorem factor_pos (ha : 0 < a) : 0 < factor a :=
  mul_pos spread_pos (by positivity)

theorem major_le (ha : 0 < a) (hs : a ≤ s) (z : Velocity) :
    major s z ≤ factor a * kernel (2*s) z := by
  have hs' := ha.trans_le hs
  let r := ‖z‖^2/(8*s)
  have hr : 0 ≤ r := by unfold r; positivity
  have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have h2 : exp (-r) * r ≤ 1 := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp r)
  have he : ‖score s z‖^2 = (2/s)*r := by
    unfold r
    rw [score_sq]
    field_simp
    ring
  unfold major factor
  rw [kernel_split hs', mul_right_comm, mul_assoc spread, neg_div, he]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ spread_pos.le)
    (kernel_pos (by positivity : 0 < 2*s) _).le
  rw [mul_add, mul_left_comm (exp (-r)) (2/s)]
  refine (add_le_add (mul_le_of_le_one_left (by positivity) h1)
    (mul_le_of_le_one_right (by positivity) h2)).trans ?_
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) ha hs
  refine le_trans ?_ (add_le_add le_rfl h)
  field_simp
  linarith

theorem major_bound (ha : 0 < a) (hs : a ≤ s) (z : Velocity) :
    major s z ≤ factor a * gain (2*a) := by
  have ha' := mul_pos zero_lt_two ha
  have h := mul_le_mul_of_nonneg_left hs zero_lt_two.le
  exact (major_le ha hs z).trans (mul_le_mul_of_nonneg_left
    ((kernel_le (ha'.trans_le h) z).trans (gain_anti ha' h)) (factor_pos ha).le)

theorem kernel_major (hs : 0 < s) (z : Velocity) : ‖kernel s z‖ ≤ major s z := by
  rw [Real.norm_of_nonneg (kernel_pos hs _).le]
  exact le_mul_of_one_le_right (kernel_pos hs z).le
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 3/(2*s))).trans (le_add_of_nonneg_right
      (sq_nonneg _)))

theorem jet_major (hs : 0 < s) (z : Velocity) : ‖jet s z‖ ≤ major s z := by
  rw [jet,norm_smul,Real.norm_of_nonneg (kernel_pos hs z).le]
  refine mul_le_mul_of_nonneg_left ?_ (kernel_pos hs z).le
  linarith only [sq_nonneg (‖score s z‖ - 1), sq_nonneg ‖score s z‖,
    show 0 < 3/(2*s) by positivity]

theorem kernel_derivative_major (hs : 0 < s) (z : Velocity) :
    ‖fderiv ℝ (kernel s) z‖ ≤ major s z := by
  rw [(kernel_space s z).fderiv, (toDual ℝ Velocity).norm_map]
  exact jet_major hs z

theorem jet_derivative_major (hs : 0 < s) (z : Velocity) :
    ‖fderiv ℝ (jet s) z‖ ≤ major s z := by
  refine (jet_derivative_bound hs z).trans (mul_le_mul_of_nonneg_left
    (add_le_add ?_ le_rfl) (kernel_pos hs z).le)
  exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3) (by positivity)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem rate_major (hs : 0 < s) (z : Velocity) : ‖rate s z‖ ≤ major s z := by
  rw [rate,norm_mul,Real.norm_of_nonneg (kernel_pos hs z).le, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (kernel_pos hs z).le
  constructor <;> linarith only [sq_nonneg ‖score s z‖,show 0 < 3/(2*s) by positivity]

end FengWangKac.ShortHeat
