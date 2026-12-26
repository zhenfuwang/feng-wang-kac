import FengWangKac.GaussianInputs
import FengWangKac.ClassicalUniform
import FengWangKac.KacBranchInputs

/-!
# The main rates without assumed logarithmic derivative bounds

The statements below expose the remaining one-particle inputs and
the weighted entropy production of the original particle solution.
The proof uses the two logarithmic estimates obtained from the Gaussian
profile and handles the energy branches internally.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- Theorem 1.3 and Corollary 1.4 under the remaining analytic inputs. -/
theorem finite_rates_of_gaussian_profile (a : InitialBounds) {l L : ℝ} (hl : 0 < l) (hL : 0 < L) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F A,
      GaussianInputs a l L f → ParticleEntropyInputs (N := n) f F A →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨G,_,H,_,hg⟩ := GaussianInputs.classical_inputs a hl hL
  obtain ⟨K,hK,hr⟩ := LocalizedFlow.finite_rates a ⟨L,l,G,H,hL,hl⟩
  exact ⟨K,hK,fun {_} hn f F A hf hF => hr hn (particleFlow a.L₀ f F A)
    (hF.flow hn (hg f hf))⟩

/-- The uniform entropy and marginal rates of Theorem 1.5. -/
theorem uniform_rates_of_gaussian_profile (a : InitialBounds) {l L : ℝ} (hl : 0 < l) (hL : 0 < L) {k B : ℝ}
    (hk : 0 < k) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F A,
      GaussianInputs a l L f → ParticleEntropyInputs (N := n) f F A →
      (∀ t, 0 < t → CarrapatosoBound k B (f t)) →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨G,_,H,_,hg⟩ := GaussianInputs.classical_inputs a hl hL
  obtain ⟨K,hK,d,hd,hr⟩ := LocalizedFlow.uniform_rates a
    ⟨L,l,G,H,hL,hl⟩ hk hB
  exact ⟨K,hK,d,hd,fun {_} hn f F A hf hF => hr hn (particleFlow a.L₀ f F A)
    (hF.flow hn (hg f hf))⟩

end FengWangKac
