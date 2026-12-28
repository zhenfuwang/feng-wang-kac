import FengWangKac.ItoPrimitive

/-! # Product increments with a finite-variation factor -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

theorem Balance.factor_endpoints [IsFiniteMeasure Q] (h : Balance Q ℱ Z u)
    (g : Primitive Q ℱ Y v) (hs : 0 ≤ s) (hh : Weight ℱ s H) (t : ℝ) :
    Endpoints Q s t (fun r => ∫ x, H x * (Y r x * Z r x) ∂Q) Y Z
      (fun w => H w.2 * u w) (fun w => H w.2 * v w) := by
  intro a b hsa hab _
  have ha := hs.trans hsa
  have hb := ha.trans hab
  have hy := g.observable.weight ha
  have hz := h.observable.weight hb
  have e := h.eq ha hab ((hh.later hsa).mul hy)
  have d := g.expect ha hab ((hh.later (hsa.trans hab)).mul hz)
  have i := (hy.local_mul (hh.local_mul h.rate)).interval ha hab
  have j := (hz.local_mul (hh.local_mul g.rate)).interval ha hab
  rw [integral_add i j]
  simp only [mul_assoc] at e d
  simp only [mul_comm (Z b _) (Y _ _)] at d
  simp only [mul_left_comm (Y a _) (H _),mul_left_comm (Z b _) (H _)]
  rw [← e,← d]
  ring

end FengWangKac.Ito
