import FengWangKac.KacGridExceptional

/-! # Geometric tails from the fourth-moment modulus -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

def Tail (Q : Measure Ω) (Y : ℝ → Ω → ℝ) (A : ℝ) : Prop :=
  ∀ (n : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t - s ≤ width n →
    Q.real (bad Y n s t) ≤ width n * (A * (64/81 : ℝ)^n)

theorem tail (h : FourthModulus Q Y) : ∃ A, 0 ≤ A ∧ Tail Q Y A := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,?_⟩
  intro n s t hs hst he
  obtain ⟨hi,hb⟩ := h hs hst (scale_pos n) (scale_le n) (he.trans_eq (width_eq _))
  have hu := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => by exact Even.pow_nonneg (by decide : Even 4) (Y t x - Y s x))
    hi (tolerance n ^ 4)
  have hp := pow_pos (tolerance_pos n) 4
  apply (mul_le_mul_iff_right₀ hp).mp
  refine (hu.trans (hb.trans (mul_le_mul_of_nonneg_right he
    (mul_nonneg hA (scale_pos n).le)))).trans_eq ?_
  rw [← decay]
  have := tolerance_pos n
  field_simp

end FengWangKac.KacProcess.Grid
