import FengWangKac.ItoVolterraSolution

/-! # Exponential evolution under every bounded past weight -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

variable [IsFiniteMeasure Q] {z : ℂ}

theorem Balance.volterra (h : Balance Q ℱ Z (fun w => Z w.1 w.2 * z))
    (hs : 0 ≤ s) (hst : s ≤ t) (hh : Weight ℱ s H) :
    Volterra s t z (fun r => ∫ x, H x * Z r x ∂Q) := by
  have hi := hh.local_mul h.rate
  constructor
  · have he := (hi.interval hs hst).integral_prod_left
    simp only [← mul_assoc,integral_mul_const] at he
    exact he
  intro r hr
  rw [h.eq hs hr.1 hh,window_integral hr.1 (hi.interval hs hr.1)]
  simp only [← mul_assoc,integral_mul_const]

theorem Balance.exponential (h : Balance Q ℱ Z (fun w => Z w.1 w.2 * z))
    (hs : 0 ≤ s) (hst : s ≤ t) (hh : Weight ℱ s H) :
    (∫ x, H x * Z t x ∂Q) =
      (∫ x, H x * Z s x ∂Q) * Complex.exp ((t - s : ℝ) * z) :=
  (h.volterra hs hst hh).solution hst

end FengWangKac.Ito
