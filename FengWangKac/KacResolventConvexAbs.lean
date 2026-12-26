import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A smooth convex approximation of absolute value

Subtracting the smoothing scale ensures that the approximation vanishes
at zero. This preserves compact support when it is applied to a test.
The tangent at each point has slope of absolute value at most one and
intercepts the vertical axis at a nonpositive value.
-/

noncomputable section
open Real Filter
open scoped ContDiff Topology

namespace FengWangKac.KacResolventConvex

def approxAbs (ε x : ℝ) : ℝ := √(x ^ 2 + ε ^ 2) - ε

variable {ε : ℝ}

private theorem positive (hε : 0 < ε) (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by positivity

theorem smooth (hε : 0 < ε) : ContDiff ℝ ∞ (approxAbs ε) :=
  (((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => (positive hε x).ne')).sub contDiff_const

theorem zero (hε : 0 < ε) : approxAbs ε 0 = 0 := by
  simp [approxAbs,sqrt_sq hε.le]

private theorem root_deriv (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun y => √(y ^ 2 + ε ^ 2)) (x / √(x ^ 2 + ε ^ 2)) x := by
  have h := (((hasDerivAt_id' x).fun_pow 2).add_const (ε ^ 2)).sqrt (positive hε x).ne'
  convert h using 1
  norm_num
  ring

theorem first (hε : 0 < ε) (x : ℝ) :
    deriv (approxAbs ε) x = x / √(x ^ 2 + ε ^ 2) :=
  ((root_deriv hε x).sub_const ε).deriv

theorem second_nonneg (hε : 0 < ε) (x : ℝ) :
    0 ≤ deriv (deriv (approxAbs ε)) x := by
  have hs := sqrt_pos.mpr (positive hε x)
  have h := ((hasDerivAt_id' x).fun_div (root_deriv hε x) hs.ne').deriv
  rw [funext (first hε),h]
  apply div_nonneg _ (sq_nonneg _)
  rw [sub_nonneg,one_mul,← mul_div_assoc,div_le_iff₀ hs]
  nlinarith [sq_sqrt (positive hε x).le,sq_nonneg ε]

private theorem lower (hε : 0 < ε) (x : ℝ) : ε ≤ √(x ^ 2 + ε ^ 2) :=
  (le_sqrt hε.le (positive hε x).le).mpr (le_add_of_nonneg_left (sq_nonneg _))

private theorem slope (hε : 0 < ε) (x : ℝ) : |deriv (approxAbs ε) x| ≤ 1 := by
  rw [first hε,abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (sqrt_pos.mpr (positive hε x)),
    one_mul,le_sqrt (abs_nonneg _) (positive hε x).le,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem tangent (hε : 0 < ε) (x : ℝ) :
    approxAbs ε x ≤ deriv (approxAbs ε) x * x := by
  rw [approxAbs,first hε,div_mul_eq_mul_div,le_div_iff₀ (sqrt_pos.mpr (positive hε x))]
  nlinarith [sq_sqrt (positive hε x).le,mul_le_mul_of_nonneg_left (lower hε x) hε.le]

theorem tangent_le_abs (hε : 0 < ε) (x y : ℝ) : deriv (approxAbs ε) x * y ≤ |y| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (slope hε x)

theorem abs_le (hε : 0 < ε) (x : ℝ) : |approxAbs ε x| ≤ |x| := by
  have h : 0 ≤ approxAbs ε x := sub_nonneg.mpr (lower hε x)
  rw [abs_of_nonneg h]
  exact (tangent hε x).trans (tangent_le_abs hε x x)

/-- A nonnegative quadratic remainder may be discarded in the resolvent
estimate. No differentiability of absolute value at zero is required. -/
theorem comparison (hε : 0 < ε) {h : ℝ} (hh : 0 ≤ h) (x y z : ℝ)
    (hz : deriv (approxAbs ε) x * y ≤ z) :
    approxAbs ε x - h * z ≤ |x - h * y| := by
  refine le_trans ?_ (tangent_le_abs hε x (x - h * y))
  linarith only [tangent hε x,mul_le_mul_of_nonneg_left hz hh]

theorem limit (x : ℝ) :
    Tendsto (fun n : ℕ => approxAbs (1 / ((n : ℝ) + 1)) x) atTop (𝓝 |x|) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [← Real.sqrt_sq_eq_abs]
  simpa [approxAbs] using ((tendsto_const_nhds (x := x ^ 2)).add (h.pow 2)).sqrt.sub h

end FengWangKac.KacResolventConvex
