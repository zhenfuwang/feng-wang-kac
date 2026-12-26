import FengWangKac.BoundedEntropyProof
import FengWangKac.BoundedEntropyRates

/-!
# Rates for the weak particle equation with product initial data

The particle hypotheses are the weak equation, the initial law and
uniqueness for that datum. The auxiliary field in the flow notation
is unused throughout this proof and can be chosen to be zero.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac
open LocalizedFlow

theorem finite_rates_of_classical_solution (a : InitialBounds) (b : LandauBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      ClassicalInputs a b f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨l,hl,U,hU,C,hC,c,hc,h⟩ := bounded_estimates a b
  obtain ⟨K,hK,hr⟩ := BoundedEntropyEstimates.finite_rates a.gaussian_pos hl hU hC.le hc
  refine ⟨K,hK,?_⟩
  intro n hn f F hf hF hi hw
  let s : LocalizedFlow n := ⟨f,F,0⟩
  exact hr hn s (h hn s hf hF hi hw)

theorem uniform_rates_of_classical_solution (a : InitialBounds) (b : LandauBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      ClassicalInputs a b f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨l,hl,U,hU,C,hC,c,hc,h⟩ := bounded_estimates a b
  obtain ⟨K,hK,d,hd,hr⟩ := BoundedEntropyEstimates.uniform_rates_of_classical a b hl hU hC.le hc
  refine ⟨K,hK,d,hd,?_⟩
  intro n hn f F hf hF hi hw
  let s : LocalizedFlow n := ⟨f,F,0⟩
  exact hr hn s (h hn s hf hF hi hw) hf

end FengWangKac
