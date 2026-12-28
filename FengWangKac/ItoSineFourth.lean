import FengWangKac.ItoFrequencyLimit

/-! # Bounded fourth-power tests obtained from two frequencies -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

def sineFourth (r x : ℝ) := sineSq r x ^ 2

theorem sineFourth_eq (hr : 0 < r) (x : ℝ) :
    sineFourth r x = (r^2)⁻¹ * (sineSq r x - sineSq (2*r) x) := by
  rw [sineFourth,sineSq,sineSq,show 2*r*x = 2*(r*x) by ring,Real.sin_two_mul]
  field_simp
  have he := Real.sin_sq_add_cos_sq (r*x)
  linear_combination (Real.sin (r*x))^2 * he

theorem sineFourth_bound (hr : 0 < r) (x : ℝ) : sineFourth r x ≤ (1/r)^4 := by
  rw [sineFourth,sineSq,← pow_mul,show (2:ℕ)*2 = 4 from rfl,← Even.pow_abs (by decide : Even 4)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 4
  rw [← abs_of_pos (by positivity : 0 < 1/r)]
  rw [abs_div,abs_div,abs_of_pos hr,abs_one]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hr.le

theorem cosine_difference (hr : 0 < r) (x : ℝ) :
    (r^2)⁻¹ * (Real.cos (2*r*x) - Real.cos (2*(2*r)*x)) ≤ 6 * sineSq r x := by
  rw [sineSq_eq hr.ne',show 2*(2*r)*x = 2*(2*r*x) by ring,Real.cos_two_mul]
  field_simp
  nlinarith [sq_nonneg (Real.cos (r*2*x) - 1)]

theorem sineFourth_limit (x : ℝ) :
    Tendsto (fun n => sineFourth (frequency n) x) atTop (𝓝 (x^4)) := by
  simpa only [sineFourth,← pow_mul] using (sineSq_zero x).pow 2

end FengWangKac.Ito
