import FengWangKac.SharpLocalFromInitial
import FengWangKac.SharpSquareContrast

/-! # Matching lower bounds for the constructed reference flow -/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

theorem optimal_from_initial {A : Velocity →L[ℝ] Velocity} {f : Velocity → ℝ}
    (hg : Lower.Anisotropic A f) :
    ∃ u, Landau.Reference f u ∧ ∀ T, 0 < T → OptimalLocalRates T u := by
  obtain ⟨a,hi⟩ := hg.initial
  have h := Landau.reference hi
  refine ⟨Landau.flow hi,h,fun _ hT => ?_⟩
  have hg' : Lower.Anisotropic A (Landau.flow hi 0) := by rwa [h.initial]
  exact optimal_local_rates hg' h.solution.nonneg h.solution.continuous h.smooth
    (fun t ht => h.mass t ht.le) h.fisher h.solution.equation hT

namespace Square

theorem example_from_initial :
    ∃ u, Landau.Reference datum u ∧
      (∀ T, 0 < T → OptimalLocalRates T u) ∧ Growth u ∧ Failure u := by
  obtain ⟨a,hi⟩ := anisotropic.initial
  have h := Landau.reference hi
  obtain ⟨hc,hl⟩ := Landau.flow_topology hi
  exact ⟨_,h,sharpness_and_growth h.initial h.solution.nonneg hc hl h.smooth h.solution.equation⟩

end Square
end FengWangKac.Sharp
