import FengWangKac.ShortHeatBasic

/-!
# Gaussian estimates for regularized densities

Spending half of the kernel decay doubles the heat time. This gives
a uniform Gaussian upper bound down to time zero. A lower bound is
needed only on compact intervals of positive times and may depend on
the particular density.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortHeat

variable {s a T α : ℝ} {g : Velocity → ℝ}

def gain (s : ℝ) := (4 * π * s) ^ (-(3 / 2) : ℝ)
def spread : ℝ := 2 ^ (3/2:ℝ)
def decay (α T : ℝ) := min (α/2) (1/(16*T))

theorem gain_pos (hs : 0 < s) : 0 < gain s := by unfold gain; positivity
theorem spread_pos : 0 < spread := by unfold spread; positivity
theorem decay_pos (hα : 0 < α) (hT : 0 < T) : 0 < decay α T := by unfold decay; positivity

theorem gain_anti (ha : 0 < a) (has : a ≤ s) : gain s ≤ gain a := by
  unfold gain
  exact rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)

theorem kernel_split (hs : 0 < s) (z : Velocity) :
    kernel s z = spread * exp (-‖z‖ ^ 2 / (8*s)) * kernel (2*s) z := by
  have h : spread * gain (2*s) = gain s := by
    unfold gain spread
    rw [show 4 * π * (2*s) = 2 * (4 * π * s) by ring,
      Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc,
      ← rpow_add (by norm_num), add_neg_cancel, rpow_zero, one_mul]
  change gain s * _ = _ * (gain (2*s) * _)
  rw [mul_mul_mul_comm, h, ← exp_add]
  ring_nf

theorem sum_sq (x y : Velocity) : ‖x‖ ^ 2 ≤ 2 * (‖x-y‖ ^ 2 + ‖y‖ ^ 2) := by
  have ht : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  nlinarith [sq_nonneg (‖x-y‖ - ‖y‖), norm_nonneg x]

theorem Admissible.flow_upper (h : Admissible α g) (hα : 0 < α)
    (hs : 0 < s) (hst : s ≤ T) (x : Velocity) :
    flow g s x ≤ spread * exp (-decay α T * ‖x‖ ^ 2) := by
  have hT := hs.trans_le hst
  have hs' := mul_pos zero_lt_two hs
  refine (integral_mono_ae (flow_integrable h.integrable hs x)
    ((kernel_integrable_shift hs' x).const_mul (spread * exp (-decay α T * ‖x‖ ^ 2))) ?_).trans_eq ?_
  · filter_upwards [h.bounds] with y hy
    refine (mul_le_mul_of_nonneg_left hy.2 (kernel_pos hs _).le).trans ?_
    rw [kernel_split hs, mul_right_comm, mul_assoc spread, ← exp_add]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ?_) spread_pos.le) (kernel_pos hs' _).le
    have h₁ : 2 * decay α T ≤ 1 / (8*s) := by
      have h₂ : decay α T ≤ 1 / (16*s) :=
        (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
      linarith only [h₂,show 2 * (1 / (16*s)) = 1 / (8*s) by ring]
    have h₂ : 2 * decay α T ≤ α := by
      linarith only [show decay α T ≤ α / 2 from min_le_left _ _]
    rw [show -‖x-y‖^2 / (8*s) = -(1/(8*s))*‖x-y‖^2 by ring]
    linarith only [mul_le_mul_of_nonneg_left (sum_sq x y) (decay_pos hα hT).le,
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖x-y‖),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖y‖)]
  · rw [integral_const_mul, kernel_shift hs', mul_one]

/-- A single lower bound for a compact time interval, obtained by retaining
the value at the origin at half the earliest time. -/
theorem Admissible.flow_lower (h : Admissible α g) (ha : 0 < a) (haT : a ≤ T) :
    ∃ c > (0:ℝ), ∀ s ∈ Icc a T, ∀ x, c * exp (-‖x‖ ^ 2 / (2*a)) ≤ flow g s x := by
  let d := gain T / gain (a/2)
  have hd : 0 < d := div_pos (gain_pos (ha.trans_le haT)) (gain_pos (half_pos ha))
  refine ⟨d * flow g (a/2) 0,mul_pos hd (h.flow_pos (half_pos ha) 0),?_⟩
  intro s hs x
  have hs' := ha.trans_le hs.1
  rw [mul_right_comm,flow,← integral_const_mul]
  refine integral_mono_ae ((flow_integrable h.integrable (half_pos ha) 0).const_mul _)
    (flow_integrable h.integrable hs' x) ?_
  filter_upwards [h.bounds] with y hy
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hy.1
  have h₁ : d * gain (a/2) ≤ gain s := by
    unfold d
    rw [div_mul_cancel₀ _ (gain_pos (half_pos ha)).ne']
    exact gain_anti hs' hs.2
  change _ * (gain (a/2) * _) ≤ gain s * _
  rw [mul_mul_mul_comm, ← exp_add, zero_sub, norm_neg]
  refine mul_le_mul h₁ (exp_le_exp.mpr ?_) (exp_pos _).le (gain_pos hs').le
  have h₂ := sum_sq (x-y) (-y)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h₂
  rw [show -‖x‖ ^ 2 / (2*a) + -‖y‖ ^ 2 / (4*(a/2)) =
    -(2*(‖x‖ ^ 2 + ‖y‖ ^ 2))/(4*a) by ring, neg_div, neg_div]
  exact neg_le_neg ((div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hs.1 (by norm_num : (0:ℝ) ≤ 4))).trans
    (div_le_div_of_nonneg_right h₂ (by positivity)))

theorem Admissible.log_bound (h : Admissible α g) (hα : 0 < α)
    (ha : 0 < a) (haT : a ≤ T) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc a T, ∀ x, |log (flow g s x) + 1| ≤ C * bracket x ^ 2 := by
  obtain ⟨c,hc,hlo⟩ := h.flow_lower ha haT
  refine ⟨|log c| + 1 + 1/(2*a),by positivity,?_⟩
  intro s hs x
  have h₁ := log_le_log (by positivity) (hlo s hs x)
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at h₁
  have h₂ := log_nonpos (h.flow_pos (ha.trans_le hs.1) x).le
    (h.flow_le_one hα (ha.trans_le hs.1) x)
  rw [show -‖x‖^2/(2*a) = -(1/(2*a))*‖x‖^2 by ring] at h₁
  rw [bracket_sq,abs_le]
  constructor <;> linarith only [h₁,h₂,neg_le_abs (log c),abs_nonneg (log c),
    sq_nonneg ‖x‖, mul_nonneg (abs_nonneg (log c)) (sq_nonneg ‖x‖),
    show 0 ≤ 1/(2*a) by positivity, show 0 ≤ (1/(2*a))*‖x‖^2 by positivity]

end FengWangKac.ShortHeat
