import FengWangKac.ItoCosine

/-! # Nonnegative sine quotients converging to the square -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

def frequency (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
def sineSq (r x : ℝ) := (Real.sin (r * x) / r) ^ 2

theorem frequency_pos (n : ℕ) : 0 < frequency n := by unfold frequency; positivity

theorem frequency_zero : Tendsto frequency atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem sineSq_zero (x : ℝ) : Tendsto (fun n => sineSq (frequency n) x) atTop (𝓝 (x^2)) := by
  have hd : HasDerivAt (fun r => Real.sin (r*x)) x 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const x).sin
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have he : Tendsto frequency atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨frequency_zero,Eventually.of_forall fun n => (frequency_pos n).ne'⟩
  simpa only [Function.comp_def,sineSq,zero_add,zero_mul,Real.sin_zero,sub_zero,
    smul_eq_mul,div_eq_inv_mul] using (hd.comp he).pow 2

theorem sineSq_le (hr : 0 < r) (x : ℝ) : sineSq r x ≤ x^2 := by
  rw [sineSq,← sq_abs,← sq_abs x]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm]
  exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul,abs_of_pos hr])

theorem sineSq_eq (hr : r ≠ 0) (x : ℝ) :
    sineSq r x = (2*r^2)⁻¹ * (1 - Real.cos (2*r*x)) := by
  rw [sineSq,div_pow,Real.sin_sq_eq_half_sub,← mul_assoc]
  field_simp

end FengWangKac.Ito
