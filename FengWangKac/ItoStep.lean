import FengWangKac.ItoUniqueness

/-! # A weighted balance on one interval -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

def Step (Q : Measure Ω) (s t : ℝ) (H : Ω → ℂ) (Z : ℝ → Ω → ℂ)
    (u : ℝ × Ω → ℂ) : Prop :=
  (∫ x, H x * Z t x ∂Q) - (∫ x, H x * Z s x ∂Q) = ∫ w, H w.2 * u w ∂window Q s t

theorem Balance.step (h : Balance Q ℱ Z u) (hs : 0 ≤ s) (hst : s ≤ t) (hh : Weight ℱ s H) :
    Step Q s t H Z u := h.eq hs hst hh

theorem Step.transfer (h : Step Q s t H Z u)
    (he : ∀ r ∈ Icc s t, ∀ x, H x * Z r x = G x * Y r x)
    (hd : ∀ r ∈ Ioc s t, ∀ x, H x * u (r,x) = G x * v (r,x)) (hst : s ≤ t) :
    Step Q s t G Y v := by
  have hi : (∫ w, H w.2 * u w ∂window Q s t) = ∫ w, G w.2 * v w ∂window Q s t := by
    apply integral_congr_ae
    filter_upwards [window_time Q s t] with w hw using hd _ hw _
  unfold Step
  simp_rw [← he t ⟨hst,le_rfl⟩,← he s ⟨le_rfl,hst⟩,← hi]
  exact h

theorem Step.join [IsFiniteMeasure Q] (h : Step Q s r H Z u) (g : Step Q r t H Z u)
    (hsr : s ≤ r) (hrt : r ≤ t) (hi : Integrable (fun w => H w.2 * u w) (window Q s t)) :
    Step Q s t H Z u := by
  unfold Step at *
  rw [window_add hsr hrt hi,← h,← g]
  ring

end FengWangKac.Ito
