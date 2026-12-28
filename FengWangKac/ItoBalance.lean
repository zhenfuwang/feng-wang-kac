import FengWangKac.ItoObservable

/-! # Weighted expectation identities for complex observables -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

def Evolution (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (Z : ℝ → Ω → ℂ)
    (u : ℝ × Ω → ℂ) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ ⦃H⦄, Weight ℱ s H →
    (∫ x, H x * Z t x ∂Q) - (∫ x, H x * Z s x ∂Q) = ∫ w, H w.2 * u w ∂window Q s t

structure Balance (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (Z : ℝ → Ω → ℂ)
    (u : ℝ × Ω → ℂ) : Prop where
  observable : Observable ℱ Z
  rate : Local Q u
  eq : Evolution Q ℱ Z u

theorem Balance.congr_rate [IsFiniteMeasure Q] (h : Balance Q ℱ Z u)
    (he : ∀ T : ℝ, 0 ≤ T → u =ᵐ[window Q 0 T] v) : Balance Q ℱ Z v := by
  refine ⟨h.observable,fun T ht => (h.rate T ht).congr (he T ht),?_⟩
  intro s t hs hst H hH
  rw [h.eq hs hst hH]
  apply integral_congr_ae
  filter_upwards [ae_mono (window_mono Q hs le_rfl) (he t (hs.trans hst))] with w hw
  rw [hw]

end FengWangKac.Ito
