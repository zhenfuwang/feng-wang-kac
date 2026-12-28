import FengWangKac.ItoEndpointLimit

/-! # Multiplying a pathwise primitive by a terminal weight -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

structure Primitive (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (Y : ℝ → Ω → ℂ)
    (v : ℝ × Ω → ℂ) : Prop where
  observable : Observable ℱ Y
  paths : Paths Q Y
  rate : Local Q v
  eq : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    ∀ᵐ x ∂Q, Y t x - Y s x = ∫ r in s..t, v (r,x)

theorem Primitive.expect [IsFiniteMeasure Q] (h : Primitive Q ℱ Y v)
    (hs : 0 ≤ s) (hst : s ≤ t) (hH : Weight ℱ t H) :
    (∫ x, H x * Y t x ∂Q) - (∫ x, H x * Y s x ∂Q) =
      ∫ w, H w.2 * v w ∂window Q s t := by
  have i := (hH.mul (h.observable.weight (hs.trans hst))).integrable Q
  have j := (hH.mul ((h.observable.weight hs).later hst)).integrable Q
  have k := (hH.local_mul h.rate).interval hs hst
  rw [← integral_sub i j,integral_prod_symm _ k]
  apply integral_congr_ae
  filter_upwards [h.eq hs hst] with x hx
  rw [← mul_sub,hx,intervalIntegral.integral_of_le hst,← integral_const_mul]

end FengWangKac.Ito
