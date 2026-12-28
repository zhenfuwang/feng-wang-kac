import FengWangKac.SharpShiftReference
import FengWangKac.SharpControlSlices

/-! # Uniform classical estimates on all strictly positive slices -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

theorem positive_reference (a : InitialBounds) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∃ G > (0 : ℝ), ∃ H > (0 : ℝ),
    ∀ u, InitialControl a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 < t → Slice l U G H (u t) ∧ LandauFluxEquationAt u t := by
  obtain ⟨L,hL,J,hJ,K,hK,hc⟩ := classical_slices a
  obtain ⟨l,hl,U,hU,G,hG,H,hH,hr⟩ := translated_reference hL hJ hK
  refine ⟨l,hl,U,hU,G,hG,H,hH,?_⟩
  intro u hi h hs hn t ht
  obtain ⟨σ,hσ⟩ := h.exists_frame
  obtain ⟨τ,hτ,hw⟩ := hc u σ hi hσ hs hn
  have hd := lt_min hτ (half_pos ht)
  exact unshift (hr u h hs hn _ hd (hw _ hd (min_le_left _ _)))
    ((min_le_right _ _).trans_lt (half_lt_self ht))

end FengWangKac.Sharp
