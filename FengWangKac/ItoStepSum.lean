import FengWangKac.ItoStep

/-! # Splitting a conditional balance over a past event -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

variable [IsFiniteMeasure Q]

theorem Step.add (h : Step Q s t H Z u) (g : Step Q s t G Z u)
    (hs : 0 ≤ s) (hst : s ≤ t) (hh : Weight ℱ s H) (hg : Weight ℱ s G)
    (ho : Observable ℱ Z) (hi : Local Q u) : Step Q s t (fun x => H x + G x) Z u := by
  unfold Step at *
  simp_rw [add_mul]
  rw [integral_add (ho.integrable_mul hh hs hst) (ho.integrable_mul hg hs hst),
    integral_add (ho.integrable_mul hh hs le_rfl) (ho.integrable_mul hg hs le_rfl),
    integral_add ((hh.local_mul hi).interval hs hst) ((hg.local_mul hi).interval hs hst),
    ← h,← g]
  ring

theorem Step.split (h : Step Q s t (D.indicator H) Z u)
    (g : Step Q s t (Dᶜ.indicator H) Z u)
    (hs : 0 ≤ s) (hst : s ≤ t) (hh : Weight ℱ s H) (hd : MeasurableSet[ℱ s] D)
    (ho : Observable ℱ Z) (hi : Local Q u) : Step Q s t H Z u := by
  have he := h.add g hs hst (hh.indicator hd) (hh.indicator hd.compl) ho hi
  have hx : (fun x => D.indicator H x + Dᶜ.indicator H x) = H := by
    funext x
    by_cases h : x ∈ D <;> simp [h]
  rwa [hx] at he

end FengWangKac.Ito
