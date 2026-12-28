import FengWangKac.ItoStepSum

/-! # Gluing the phase evolution at a deterministic time -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

theorem balance_of_split [IsFiniteMeasure Q] (ho : Observable ℱ Z) (hi : Local Q u)
    (hl : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ a → ∀ ⦃H⦄, Weight ℱ s H → Step Q s t H Z u)
    (hr : ∀ ⦃s t⦄, a ≤ s → s ≤ t → ∀ ⦃H⦄, Weight ℱ s H → Step Q s t H Z u) :
    Balance Q ℱ Z u := by
  refine ⟨ho,hi,?_⟩
  intro s t hs hst H hh
  rcases le_total t a with ht|ht
  · exact hl hs hst ht hh
  rcases le_total a s with he|he
  · exact hr he hst hh
  exact (hl hs he le_rfl hh).join (hr le_rfl ht (hh.later he)) he ht
    ((hh.local_mul hi).interval hs hst)

end FengWangKac.Ito
