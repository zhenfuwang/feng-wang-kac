import FengWangKac.SharpDualNear
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The small-volume gain for a short pair
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

open Metric
variable {N r : ℕ} {l H : ℝ} {f : Velocity → ℝ}

def nearCost (l H : ℝ) (r : ℕ) :=
  27^r * polynomialCost l H (3*r) * (π*4/3)

theorem nearCost_pos (hl : 0 < l) (hh : 0 < H) (hr : 0 < r) :
    0 < nearCost l H r := by
  have hp := polynomialCost_pos hl hh (show 0 < 3*r by positivity)
  unfold nearCost
  positivity

theorem near_pointwise (hl : 0 < l) (hh : 0 < H) (hN : 0 < N) (hr : 0 < r)
    (v w : Velocity) {y : ℝ} (hy : 0 ≤ y) (he : y ≤ H * exp (-l*‖w‖^2)) :
    near N v w ^ r * y ≤
      (closedBall v ((N:ℝ)^(-(1/2):ℝ))).indicator
        (fun _ => 27^r * polynomialCost l H (3*r)) w := by
  have hp := polynomialCost_pos hl hh (show 0 < 3*r by positivity)
  by_cases hw : w ∈ closedBall v ((N:ℝ)^(-(1/2):ℝ))
  · rw [Set.indicator_of_mem hw]
    have h := pow_le_pow_left₀ (near_nonneg N v w) (near_bound hN v w) r
    refine (mul_le_mul_of_nonneg_right h hy).trans ?_
    rw [mul_pow,← pow_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((polynomial_gaussian hl hh (by positivity) w he).trans
      (mul_le_of_le_one_right hp.le (exp_le_one_iff.mpr
        (by nlinarith [sq_nonneg ‖w‖])))) (by positivity)
  have h : ¬ N * ‖v-w‖^2 < 1 := fun hd => hw
    (mem_closedBall.mpr (by rw [dist_eq_norm,norm_sub_rev]; exact near_distance hN hd))
  rw [Set.indicator_of_notMem hw,near,if_neg h,zero_pow hr.ne',zero_mul]

theorem near_moment (hl : 0 < l) (hh : 0 < H) (hN : 0 < N) (hr : 0 < r)
    (hf : GaussianProfile l H f) (v : Velocity) :
    (∫ w, near N v w ^ r ∂(hf.toPositiveDensity.law : Measure Velocity)) ≤
      nearCost l H r * (N:ℝ)^(-(3/2):ℝ) := by
  let d := (N:ℝ)^(-(1/2):ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  have hi : Integrable ((closedBall v d).indicator
      (fun _ => 27^r * polynomialCost l H (3*r))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall v d).measure_ne_top)
  refine (density_comparison hf ((near_test hN v).meas.pow_const _)
    (fun w => pow_nonneg (near_nonneg _ _ _) _) hi ?_).trans_eq ?_
  · exact hf.upper.mono fun w hw => near_pointwise hl hh hN hr v w (hf.pos w).le hw
  have hv : volume.real (closedBall v d) = d ^ 3 * (π * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hd,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  have he : d^3 = (N:ℝ)^(-(3/2):ℝ) := by
    rw [← rpow_natCast]
    unfold d
    rw [← rpow_mul (Nat.cast_nonneg N)]
    norm_num
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,hv,he,nearCost]
  ring

end FengWangKac.Sharp.DualFlux
