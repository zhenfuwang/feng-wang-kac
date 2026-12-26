import FengWangKac.Conservation

/-!
# Initial tests for the Kac martingale problem

The integrated identity is the consequence of the martingale property
obtained by multiplying by a bounded continuous function of the initial
state and taking expectations. It only uses the time-zero tests of the
full martingale problem. The parameter L allows either expression for
the generator in Section 1.2.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace FengWangKac

structure KacPathIdentity {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (X : ℝ → Ω → Configuration N)
    (L : (Configuration N → ℝ) → Configuration N → ℝ) : Prop where
  measurable : ∀ t, 0 ≤ t → AEMeasurable (X t) μ
  weak : ∀ φ : Configuration N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ h : Configuration N → ℝ, Continuous h → (∃ C : ℝ, ∀ V, |h V| ≤ C) →
    ∀ t : ℝ, 0 ≤ t →
      (∀ᵐ s ∂volume.restrict (Set.Icc 0 t), Integrable (fun x => L φ (X s x) * h (X 0 x)) μ) ∧
      IntervalIntegrable (fun s => ∫ x, L φ (X s x) * h (X 0 x) ∂μ) volume 0 t ∧
      (∫ x, φ (X t x) * h (X 0 x) ∂μ) = (∫ x, φ (X 0 x) * h (X 0 x) ∂μ) +
        ∫ s in (0:ℝ)..t, ∫ x, L φ (X s x) * h (X 0 x) ∂μ

end FengWangKac
