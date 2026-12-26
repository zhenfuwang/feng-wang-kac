import FengWangKac.SharpLocalHolder

/-!
# One- and two-label tests for a change of probability

The test identities include every ordered choice of distinct labels.
Weights are densities relative to the indicated product reference.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {m : ℕ}

structure LabelTests (μ : Measure α) (r : (Fin m → α) → ℝ)
    (a : α → ℝ) (b : α × α → ℝ) : Prop where
  mass : (∫ x, a x ∂μ) = 1
  int_a : Integrable a μ
  int_b : Integrable b (μ.prod μ)
  one : ∀ i : Fin m, ∀ h : α → ℝ, Test h →
    (∫ X, r X * h (X i) ∂law μ m) = ∫ x, a x * h x ∂μ
  two : ∀ i j : Fin m, i ≠ j → ∀ h : α × α → ℝ, Test h →
    (∫ X, r X * h (X i,X j) ∂law μ m) = ∫ z, b z * h z ∂μ.prod μ

end FengWangKac.Sharp
