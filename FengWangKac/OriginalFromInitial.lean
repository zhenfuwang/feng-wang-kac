import FengWangKac.LandauReference

/-!
# The two main theorems of Feng and Wang from Assumption 1.2

The Landau reference is constructed once for each datum, before the
particle count is chosen. The estimates hold for every weak solution
from the same product law, including all choices of density representative.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-- Theorems 1.3 and 1.5, Corollary 1.4 and Proposition 1.6 with both
Cauchy problems solved in Lean. All five constants precede the datum. -/
theorem original_from_initial (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {f : Velocity → ℝ} (hi : InitialDensity a f),
      let u := Landau.flow hi
      Landau.Reference f u ∧
      (∀ b, Landau.Reference f b → EqOn u b (Ici 0)) ∧
      (∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ u t v ∧
        u t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (u t) v‖ ≤ C * bracket v ∧
        √(hessianSquare (logDensity (u t)) v) ≤ C * bracket v ^ 2) ∧
      ∀ {n : ℕ}, 0 < n →
        (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
          F 0 = tensorDensity f ∧ UniqueWeakKacFrom F ∧ OriginalRates K D d u F) ∧
        ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
          F 0 =ᵐ[volume] tensorDensity f → OriginalRates K D d u F := by
  obtain ⟨K,hK,D,hD,d,hd,c,hc,C,hC,h⟩ := original_paper_estimates a
  refine ⟨K,hK,D,hD,d,hd,c,hc,C,hC,?_⟩
  intro f hi
  have hu := Landau.reference hi
  have hr := h _ (hu.density hi) hu.solution.nonneg hu.solution.continuous hu.smooth
    (fun t ht => hu.mass t ht.le) hu.fisher hu.solution.equation
  refine ⟨hu,fun _ => Landau.flow_unique hi,hr.1,?_⟩
  intro n hn
  obtain ⟨⟨F,hF,h₀,hU⟩,ha⟩ := hr.2 hn
  have hb := ha F hF (Filter.EventuallyEq.of_eq h₀)
  rw [hu.initial] at h₀ ha
  exact ⟨⟨F,hF,h₀,hU,hb⟩,ha⟩

end FengWangKac
