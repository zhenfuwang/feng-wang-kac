import FengWangKac.WeakMass
import FengWangKac.WeakTimeMassLimit

/-!
# Mass conservation from the upper Gaussian bound

Only local smoothness on positive times enters the test-function
argument. In particular neither a global bound on spatial derivatives
nor integrability of the physical mass flux is needed.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.IsClassicalLandauSolution

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {A α : ℝ}

/-- Conservation for arbitrary initial mass. -/
theorem mass_eq_initial_of_upper (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hA : 0 < A) (hα : 0 < α)
    (hu : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    ∀ t, 0 ≤ t → (∫ v, f t v) = ∫ v, f 0 v := by
  refine WeakTimeMass.conserved h hs hA hα hu ?_
  intro t ht φ hφ hc
  exact (WeakTimeMass.weight h hA hα hu t ht).weak_mass
    (WeakTimeMass.spatial hs t ht) hφ hc (σ t) (h.factor t ht)

/-- The initial normalization propagates to all nonnegative times. -/
theorem mass_of_upper (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hA : 0 < A) (hα : 0 < α)
    (hu : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    ∀ t, 0 ≤ t → (∫ v, f t v) = 1 :=
  fun t ht => (h.mass_eq_initial_of_upper hs hA hα hu t ht).trans hi.mass

end FengWangKac.IsClassicalLandauSolution
