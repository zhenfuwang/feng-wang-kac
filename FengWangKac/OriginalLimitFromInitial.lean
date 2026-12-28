import FengWangKac.OriginalFromInitial
import FengWangKac.OriginalPropagation

/-! # The mean-field limit and the continuity class from the initial density -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {a : InitialBounds} {f : Velocity → ℝ}

theorem Landau.flow_topology (hi : InitialDensity a f) :
    ContinuousLandauC0 (flow hi) ∧ ContinuousLandauL1 (flow hi) := by
  have h := reference hi
  exact (h.solution.exists_frame.choose_spec.local_norms_iff_c0_l1 (h.density hi) h.smooth).mp
    (flow_complete hi).norms

theorem propagation_from_initial (hi : InitialDensity a f) :
    (∃ F, ProductEvolution F f) ∧ ∀ F, ProductEvolution F f → Propagation F (Landau.flow hi) := by
  have h := Landau.reference hi
  have he := original_propagation (h.density hi) h.solution.nonneg h.solution.continuous h.smooth
    (fun t ht => h.mass t ht.le) h.fisher h.solution.equation
  rw [h.initial] at he
  exact he

end FengWangKac
