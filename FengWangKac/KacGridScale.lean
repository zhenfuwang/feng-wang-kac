import FengWangKac.KacProcessFourthMoment

/-! # Time grids adapted to the fourth-moment estimate -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

def count (n : ℕ) : ℕ := 256 ^ n
def scale (n : ℕ) : ℝ := (1/4 : ℝ)^n
def width (n : ℕ) : ℝ := (count n : ℝ)⁻¹
def tolerance (n : ℕ) : ℝ := (3/4 : ℝ)^n

theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_le (n : ℕ) : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem width_pos (n : ℕ) : 0 < width n := inv_pos.mpr (by exact_mod_cast count_pos n)
theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity
theorem tolerance_le (n : ℕ) : tolerance n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem width_eq (n : ℕ) : width n = scale n ^ 4 := by
  simp only [width,count,Nat.cast_pow,scale,pow_right_comm (1/4 : ℝ) n 4,← inv_pow]
  norm_num

theorem count_width (n : ℕ) : (count n : ℝ) * width n = 1 :=
  mul_inv_cancel₀ (by exact_mod_cast (count_pos n).ne')

theorem width_le (n : ℕ) : width n ≤ 1 := by
  rw [width_eq]
  exact pow_le_one₀ (scale_pos _).le (scale_le _)

theorem tolerance_succ (n : ℕ) : tolerance (n+1) = tolerance n * (3/4) := pow_succ _ _

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)

theorem decay (n : ℕ) : scale n / tolerance n ^ 4 = (64/81 : ℝ)^n := by
  rw [scale,tolerance,pow_right_comm (3/4 : ℝ) n 4,← div_pow]
  norm_num

end FengWangKac.KacProcess.Grid
