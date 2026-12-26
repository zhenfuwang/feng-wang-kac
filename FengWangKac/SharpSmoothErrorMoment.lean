import FengWangKac.SharpSmoothBounds
import FengWangKac.SharpSmoothMoment

/-!
# Second-order control of the exponential of the scalar error

The linear growth bound controls the exponential factor. The bound
proportional to the radius is used only on the square of the error.
This yields a constant independent of the radius, after extracting
the factor h².
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {l L G H h : ℝ}

theorem Slice.scalar_continuous (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) :
    Continuous (scalarError h f) := by
  have b := d.averaged hh hh'
  exact (((smooth_contDiff (divergence_cont d.massFlux) hh).continuous.sub
    (divergence_cont b.massFlux))).div b.diff.continuous (fun v => (b.profile.pos v).ne')

theorem error_exp_taylor (x : ℝ) :
    exp x ≤ 1 + x + 2 * x ^ 2 * exp |x| := by
  have he := one_le_exp (abs_nonneg x)
  by_cases hx : |x| ≤ 1
  · linarith only [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le hx), sq_nonneg x,
      mul_le_mul_of_nonneg_left he (sq_nonneg x)]
  · have hs : 1 ≤ x ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one (not_le.mp hx).le 2
    linarith only [exp_le_exp.mpr (le_abs_self x), neg_le_abs x, add_one_le_exp |x|,
      mul_le_mul_of_nonneg_right hs (exp_pos |x|).le]


theorem error_weight_bound {x C z : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hh : 0 < h) (hh' : h ≤ 1)
    (hz : |z| ≤ C * min x (h * x^2 * exp (C*h*x))) :
    z^2 * exp |z| ≤ C^2 * h^2 * exp ((4 + 3*C)*x) := by
  have h₁ := hz.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
  have h₂ := hz.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  have hx' : x ≤ exp x := by linarith only [add_one_le_exp x]
  have he : C*h*x ≤ C*x := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC hh') hx
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' 2) hh.le)
      (exp_le_exp.mpr he) (exp_pos _).le (by positivity)) hC)
  rw [← Real.exp_nat_mul,Nat.cast_ofNat, mul_assoc h,← exp_add] at h₃
  have h₄ := pow_le_pow_left₀ (abs_nonneg z) h₃ 2
  rw [sq_abs,mul_pow,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat] at h₄
  refine (mul_le_mul h₄ (exp_le_exp.mpr h₁) (exp_pos _).le (by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_assoc (C^2 * h^2),← exp_add]
  ring_nf

def errorMomentScale (l L G H : ℝ) :=
  let C := comparisonScale l L G H
  2 * C^2 * momentBound (lowerScale l L) (upperScale l L) (4 + 3*C) 1

theorem errorMomentScale_nonneg (l L G H : ℝ) (hL : 0 < L) :
    0 ≤ errorMomentScale l L G H :=
  mul_nonneg (by positivity)
    (momentBound_nonneg (show 0 < upperScale l L by unfold upperScale; positivity) _ _ _)

theorem Slice.error_square (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) :
    let e := scalarError h f
    Integrable (fun v => e v ^ 2 * exp |e v| * smooth h f v) ∧
    2 * (∫ v, e v ^ 2 * exp |e v| * smooth h f v) ≤ errorMomentScale l L G H * h^2 := by
  let C := comparisonScale l L G H
  let e := scalarError h f
  let g := fun v => e v ^ 2 * exp |e v|
  have hc : Continuous e := d.scalar_continuous hh hh'
  have hg : Continuous g := (hc.pow 2).mul hc.abs.rexp
  have hp (v) : 0 ≤ g v := mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hb (v) : |g v| ≤ C^2 * h^2 * exp ((4 + 3*C)*bracket v) := by
    rw [abs_of_nonneg (hp v)]
    exact error_weight_bound (bracket_pos _).le (comparisonScale_pos _ _ _ _).le
      hh hh' (d.uniform_errors hh hh' v).2
  have b := d.averaged hh hh'
  have he := exp_moment b.lower b.upper (by positivity : 0 ≤ C ^ 2 * h ^ 2)
    one_pos b.profile hg.measurable hb
  simp only [abs_of_nonneg (hp _),Real.rpow_one] at he
  refine ⟨he.1,(mul_le_mul_of_nonneg_left he.2 zero_le_two).trans_eq ?_⟩
  unfold errorMomentScale C
  ring

end FengWangKac.Sharp
