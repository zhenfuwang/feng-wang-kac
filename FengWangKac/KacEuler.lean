import FengWangKac.KacEulerDerivative

/-!
# An implicit Euler construction for a weak evolution

The resolvent condition allows a new dual functional at each time step.
No linear or consistent choice of these functionals is assumed. A common
weak-star limit and a discrete first-order estimate suffice to identify
the evolution on the dense test range.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

variable {D E : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct a weak trajectory in the dual unit ball. The underlying
`KacEuler.Trajectory` also gives continuity on all observables and
classical differentiability at positive times on the test range. -/
theorem implicit_euler (T G : D →ₗ[ℝ] E) (hd : DenseRange T)
    (step : ∀ h : ℝ, 0 < h → ∀ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 →
      ∃ φ : E →L[ℝ] ℝ, ‖φ‖ ≤ 1 ∧ ∀ x, φ (T x - h • G x) = ℓ (T x))
    (ℓ₀ : E →L[ℝ] ℝ) (hℓ : ‖ℓ₀‖ ≤ 1) :
    ∃ u : ℝ → E →L[ℝ] ℝ, (∀ t, ‖u t‖ ≤ 1) ∧ u 0 = ℓ₀ ∧
      ∀ x : D, ∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s => u s (G x)) volume 0 t ∧
        u t (T x) = ℓ₀ (T x) + ∫ s in (0 : ℝ)..t, u s (G x) := by
  obtain ⟨u⟩ := KacEuler.trajectory_exists step hℓ
  exact ⟨u.value,u.bounded,u.initial,u.equation hd⟩

end FengWangKac
