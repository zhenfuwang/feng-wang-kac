import FengWangKac.UpperInputs
import FengWangKac.GaussianRates

/-!
# Finite and uniform estimates under one upper envelope

Both statements use the same hypotheses. The lower envelope, mass,
both logarithmic estimates and one-particle relaxation are derived
within the proof.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- Theorem 1.3 and Corollary 1.4 under the remaining analytic inputs. -/
theorem finite_rates_of_upper (a : InitialBounds) {B α : ℝ} (hB : 0 < B) (hα : 0 < α) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F A,
      UpperInputs a B α f → ParticleEntropyInputs (N := n) f F A →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨l,hl,L,hL,hg⟩ := UpperInputs.gaussian_inputs a hB hα
  obtain ⟨K,hK,hr⟩ := finite_rates_of_gaussian_profile a hl hL
  exact ⟨K,hK,fun {_} hn f F A hf => hr hn f F A (hg f hf)⟩

/-- The uniform entropy and marginal rates of Theorem 1.5. -/
theorem uniform_rates_of_upper (a : InitialBounds) {B α : ℝ} (hB : 0 < B) (hα : 0 < α) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F A,
      UpperInputs a B α f → ParticleEntropyInputs (N := n) f F A →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨l,hl,L,hL,hg⟩ := UpperInputs.gaussian_inputs a hB hα
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_gaussian_profile a hl hL
  exact ⟨K,hK,d,hd,fun {_} hn f F A hf => hr hn f F A (hg f hf)⟩

end FengWangKac
