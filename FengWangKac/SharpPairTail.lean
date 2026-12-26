import FengWangKac.SharpPairTailSum
import FengWangKac.SharpPairTailFactor

/-!
# The mixed negative logarithm estimate for exceptional pairs

The cost depends on the count moment constant and the fourth power of
the likelihood budget. It uses no lower bound on the marginal density.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace FengWangKac.Sharp.Pair
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {a : α → ℝ} {b : α × α → ℝ} {r : (Fin m → α) → ℝ} {u A : ℝ}

theorem tail_estimate (ht : LabelTests μ r a b) (hl : Likelihood (law μ m) r u A)
    (hc : Real.HolderConjugate u q) (hm : 2 ≤ m) (hq : 0 < q)
    (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ z, 0 ≤ b z)
    (hi : Integrable (fun x => Λ (a x) 1) μ)
    (hd : (m:ℝ) * (∫ x, Λ (a x) 1 ∂μ) ≤ A) :
    IntegrableOn (fun z => b z * minusLog (a z.2)) (bad a ×ˢ bad a) (μ.prod μ) ∧
    (m:ℝ)^2 * (∫ z in bad a ×ˢ bad a, b z * minusLog (a z.2) ∂μ.prod μ) ≤
      (tailFactor q * A)^4 := by
  have hT := (bad_measurable ha).prod (bad_measurable ha)
  have hh := pair_cost ht hl hm ha ha₀ hb₀
  have he : (fun z => b z * tailPair a z) = (bad a ×ˢ bad a).indicator
      (fun z => b z * minusLog (a z.2)) := by
    funext z
    by_cases hz : z ∈ bad a ×ˢ bad a <;> simp [tailPair,hz]
  rw [he,integrable_indicator_iff hT,integral_indicator hT] at hh
  exact ⟨hh.1,hh.2.trans (cube_cost hl hc hm hq ha ha₀ hi hd)⟩

end FengWangKac.Sharp.Pair
