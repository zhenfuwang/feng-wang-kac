import FengWangKac.SharpBorelMarginal
import FengWangKac.SharpLocalLog

/-! # A finite power moment supplies the entropy integrability -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

theorem entropy_bound {z : ℝ} (hz : 0 ≤ z) (hp : 1 < p) :
    ‖z * log z‖ ≤ 1 + z^p / (p-1) := by
  have ha := sub_pos.mpr hp
  have hb : 0 ≤ z^p / (p-1) := div_nonneg (rpow_nonneg hz _) ha.le
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · rcases hz.eq_or_lt with rfl|h
    · simp only [zero_mul]
      linarith
    have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
    rw [Real.log_inv,sub_mul,inv_mul_cancel₀ h.ne'] at hl
    linarith
  refine (mul_le_mul_of_nonneg_left (log_le_rpow_div hz ha) hz).trans ?_
  rw [← mul_div_assoc]
  have he : z * z^(p-1) = z^p := by
    have he := Real.rpow_add_of_nonneg hz zero_le_one ha.le
    rwa [show 1 + (p-1) = p by ring,Real.rpow_one,eq_comm] at he
  rw [he]
  exact le_add_of_nonneg_left zero_le_one

theorem integrable_entropy [IsFiniteMeasure μ] {R : E → ℝ} (hr : Measurable R)
    (hn : 0 ≤ᵐ[μ] R) (hp : 1 < p) (hi : Integrable (fun x => R x ^ p) μ) :
    Integrable (fun x => R x * log (R x)) μ := by
  refine ((integrable_const 1).add (hi.div_const (p-1))).mono'
    (Real.continuous_mul_log.measurable.comp hr).aestronglyMeasurable ?_
  filter_upwards [hn] with x hx
  exact entropy_bound hx hp

end FengWangKac.Sharp.Borel
