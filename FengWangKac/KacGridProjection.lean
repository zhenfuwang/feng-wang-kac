import FengWangKac.KacGridScale

/-! # Lower projection to a finite time grid -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

def point (n k : ℕ) : ℝ := k * width n
def index (n : ℕ) (t : ℝ) : ℕ := ⌊t / width n⌋₊
def lower (n : ℕ) (t : ℝ) : ℝ := point n (index n t)

theorem point_nonneg (n k : ℕ) : 0 ≤ point n k :=
  mul_nonneg (Nat.cast_nonneg _) (width_pos _).le

theorem point_mono (n : ℕ) : StrictMono (point n) :=
  fun _ _ h => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (width_pos _)

theorem point_end (n M : ℕ) : point n (M * count n) = M := by
  rw [point,Nat.cast_mul,mul_assoc,count_width,mul_one]

theorem point_succ (n k : ℕ) : point n (k+1) = point n k + width n := by
  rw [point,point,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem lower_nonneg (n : ℕ) (t : ℝ) : 0 ≤ lower n t := point_nonneg _ _

theorem lower_le (n : ℕ) (ht : 0 ≤ t) : lower n t ≤ t :=
  (le_div_iff₀ (width_pos _)).mp (Nat.floor_le (div_nonneg ht (width_pos _).le))

theorem lt_next (n : ℕ) (t : ℝ) : t < point n (index n t + 1) := by
  rw [point,Nat.cast_add,Nat.cast_one]
  exact (div_lt_iff₀ (width_pos _)).mp (Nat.lt_floor_add_one _)

theorem lower_error (n : ℕ) (t : ℝ) : t - lower n t < width n := by
  have h := lt_next n t
  rw [point_succ] at h
  exact sub_lt_iff_lt_add'.mpr h

theorem index_le (n : ℕ) (ht : 0 ≤ t) (hm : t ≤ M) : index n t ≤ M * count n := by
  apply (point_mono n).le_iff_le.mp
  rw [point_end]
  exact (lower_le n ht).trans hm

theorem index_mono (n : ℕ) : Monotone (index n) := fun _ _ h =>
  Nat.floor_mono (div_le_div_of_nonneg_right h (width_pos n).le)

end FengWangKac.KacProcess.Grid
