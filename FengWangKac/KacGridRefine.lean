import FengWangKac.KacGridProjection

/-! # Adjacent scales and neighboring lower projections -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

theorem point_refine (n k : ℕ) : point (n+1) (k * 256) = point n k := by
  simp only [point,width,count,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev]
  ring

theorem index_refine (n : ℕ) (ht : 0 ≤ t) :
    index n t * 256 ≤ index (n+1) t ∧ index (n+1) t ≤ index n t * 256 + 256 := by
  have he : index n t * 256 < index (n+1) t + 1 := by
    apply (point_mono (n+1)).lt_iff_lt.mp
    rw [point_refine]
    exact (lower_le n ht).trans_lt (lt_next _ _)
  have hu : index (n+1) t < (index n t + 1) * 256 := by
    apply (point_mono (n+1)).lt_iff_lt.mp
    rw [point_refine]
    exact (lower_le _ ht).trans_lt (lt_next _ _)
  omega

theorem index_close (ht : 0 ≤ t) (hd : t - s ≤ width n) : index n t ≤ index n s + 1 := by
  have h : index n t < (index n s + 1) + 1 := by
    apply (point_mono n).lt_iff_lt.mp
    rw [point_succ n (index n s + 1)]
    exact (lower_le n ht).trans_lt (by linarith [lt_next n s])
  exact Nat.le_of_lt_succ h

end FengWangKac.KacProcess.Grid
