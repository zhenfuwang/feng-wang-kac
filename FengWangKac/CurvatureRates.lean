import FengWangKac.CurvatureInputs
import FengWangKac.ClassicalUniform
import FengWangKac.KacBranchInputs

/-!
# Both main rates for the unlocalized solutions

The statements below expose the remaining one-particle inputs and
the weighted entropy production of the original particle solution.
They require neither an independent gradient estimate nor a separate
solution, score or entropy hypothesis on either energy branch.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- Theorem 1.3 and Corollary 1.4 under the remaining analytic inputs. -/
theorem finite_rates_of_curvature (a : InitialBounds) (b : CurvatureBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F A,
      CurvatureInputs a b f → ParticleEntropyInputs (N := n) f F A →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨G,_,hg⟩ := CurvatureInputs.classical_inputs a b
  obtain ⟨K,hK,hr⟩ := LocalizedFlow.finite_rates a ⟨b.A,b.α,G,b.H,b.A_pos,b.α_pos⟩
  exact ⟨K,hK,fun {_} hn f F A hf hF => hr hn (particleFlow a.L₀ f F A)
    (hF.flow hn (hg f hf))⟩

/-- The uniform entropy and marginal rates of Theorem 1.5. -/
theorem uniform_rates_of_curvature (a : InitialBounds) (b : CurvatureBounds) {k B : ℝ}
    (hk : 0 < k) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F A,
      CurvatureInputs a b f → ParticleEntropyInputs (N := n) f F A →
      (∀ t, 0 < t → CarrapatosoBound k B (f t)) →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨G,_,hg⟩ := CurvatureInputs.classical_inputs a b
  obtain ⟨K,hK,d,hd,hr⟩ := LocalizedFlow.uniform_rates a
    ⟨b.A,b.α,G,b.H,b.A_pos,b.α_pos⟩ hk hB
  exact ⟨K,hK,d,hd,fun {_} hn f F A hf hF => hr hn (particleFlow a.L₀ f F A)
    (hF.flow hn (hg f hf))⟩

end FengWangKac
