import FengWangKac.ParticleFisherRates
import FengWangKac.MomentInputs

/-!
# Entropy and marginal estimates from preliminary moments

The one-particle assumptions include a uniform bound on the density
and a uniform moment of order 44. The particle
assumptions include finite distributional Fisher information almost
everywhere in time and production for compact energy weights. The
constants are uniform over the number of particles, both solutions
and the choice of weak score.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- Theorem 1.3 and Corollary 1.4 without a separate score parameter. -/
theorem finite_rates_of_moments (a : InitialBounds) {B M : ℝ}
    (hB : 0 < B) (hM : 0 < M) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      MomentInputs a B M f → ParticleFisherInputs (N := n) f F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨P,hP,hp⟩ := MomentInputs.polynomial_inputs a hB hM
  obtain ⟨K,hK,hr⟩ := finite_rates_of_polynomial_fisher a hP
  refine ⟨K,hK,?_⟩
  intro n hn f F hf
  exact hr hn f F (hp f hf)

/-- Theorem 1.5 for the same solutions, uniformly in time. -/
theorem uniform_rates_of_moments (a : InitialBounds) {B M : ℝ}
    (hB : 0 < B) (hM : 0 < M) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      MomentInputs a B M f → ParticleFisherInputs (N := n) f F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨P,hP,hp⟩ := MomentInputs.polynomial_inputs a hB hM
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_polynomial_fisher a hP
  refine ⟨K,hK,d,hd,?_⟩
  intro n hn f F hf
  exact hr hn f F (hp f hf)

end FengWangKac
