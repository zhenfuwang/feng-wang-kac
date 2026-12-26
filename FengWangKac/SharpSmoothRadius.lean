import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choice of the smoothing scale

The Gaussian and power estimates apply uniformly in the auxiliary exponent.
For the last transfer to the original initial data, the logarithmic factor
is harmless for every fixed positive exponent.
-/

noncomputable section
open Real Filter Topology

namespace FengWangKac.Sharp

variable {N : ℕ} {η : ℝ}

def smoothingRadius (N : ℕ) (η : ℝ) : ℝ := (N : ℝ) ^ (-1/2 - η)

theorem smoothingRadius_pos (hN : 0 < N) (η : ℝ) : 0 < smoothingRadius N η :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem smoothingRadius_le_one (hN : 0 < N) (hη : 0 ≤ η) : smoothingRadius N η ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)

theorem smoothingRadius_sq (hN : 0 < N) (η : ℝ) :
    (N : ℝ) * smoothingRadius N η ^ 2 = (N : ℝ) ^ (-(2*η)) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold smoothingRadius
  rw [← Real.rpow_mul_natCast hp.le]
  calc
    _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((-1/2 - η) * (↑(2 : ℕ) : ℝ)) := by
      rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; norm_num; ring

theorem smoothingRadius_budget (hN : 0 < N) (hη : 0 ≤ η) :
    (N : ℝ) * smoothingRadius N η ^ 2 ≤ 1 := by
  rw [smoothingRadius_sq hN]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)

theorem smoothingRadius_fourth (hN : 0 < N) (η : ℝ) :
    (N : ℝ)^2 * smoothingRadius N η ^ 4 = (N : ℝ) ^ (-(4*η)) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, ← mul_pow, smoothingRadius_sq hN,
    ← Real.rpow_mul_natCast hp.le]
  congr 1
  norm_num
  ring

theorem smoothingRadius_transfer_le (hN : 0 < N) (hη : 0 < η) :
    (N : ℝ)^2 * smoothingRadius N η ^ 4 * (1 + log N) ≤ 1 + 1 / (4*η) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by positivity
  have hr : 0 < 4*η := by positivity
  rw [smoothingRadius_fourth hN,mul_add,mul_one]
  refine add_le_add (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hr.le)) ?_
  rw [Real.rpow_neg hp.le, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hr]
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (4*η))
  rw [Real.log_rpow hp] at hl
  linarith

theorem smoothingRadius_transfer_tendsto (hη : 0 < η) :
    Tendsto (fun N : ℕ => (N : ℝ)^2 * smoothingRadius N η ^ 4 * (1 + log N)) atTop (𝓝 0) := by
  have hr : 0 < 4*η := by positivity
  have ht := (tendsto_rpow_neg_atTop hr).add (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  rw [zero_add] at ht
  refine (ht.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, smoothingRadius_fourth hn, Real.rpow_neg (Nat.cast_nonneg n)]
  ring

end FengWangKac.Sharp
