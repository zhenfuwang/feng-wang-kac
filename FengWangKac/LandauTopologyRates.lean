import FengWangKac.LandauTopology
import FengWangKac.LandauLocalRates

/-!
# The particle rates under continuity hypotheses on the Landau solution

The estimates use the same constants as the local norm formulation.
The four pairs of statements cover the two natural Banach norms,
continuity in the uniform norm with a scalar mass condition, and a tail condition
which can be checked directly on the density.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-! ## Continuity in C₀ and L¹ -/

theorem finite_rates_of_c0_l1 (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousLandauC0 f → ContinuousLandauL1 f →
      IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨K,hK,hr⟩ := finite_rates_of_local_norms a
  refine ⟨K,hK,?_⟩
  intro n hn f σ F hi h hs hc hm
  exact hr hn f σ F hi h hs ((h.local_norms_iff_c0_l1 hi hs).mpr ⟨hc,hm⟩)

theorem uniform_rates_of_c0_l1 (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousLandauC0 f → ContinuousLandauL1 f →
      IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_local_norms a
  refine ⟨K,hK,d,hd,?_⟩
  intro n hn f σ F hi h hs hc hm
  exact hr hn f σ F hi h hs ((h.local_norms_iff_c0_l1 hi hs).mpr ⟨hc,hm⟩)

/-! ## Continuity in C₀ and continuity of the scalar mass -/

theorem finite_rates_of_c0_continuous_mass (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousLandauC0 f → ContinuousOn (fun t => ∫ v, f t v) (Ici 0) →
      IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨K,hK,hr⟩ := finite_rates_of_local_norms a
  refine ⟨K,hK,?_⟩
  intro n hn f σ F hi h hs hc hm
  exact hr hn f σ F hi h hs ((h.local_norms_iff_c0_continuous_mass hi hs).mpr ⟨hc,hm⟩)

theorem uniform_rates_of_c0_continuous_mass (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousLandauC0 f → ContinuousOn (fun t => ∫ v, f t v) (Ici 0) →
      IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_local_norms a
  refine ⟨K,hK,d,hd,?_⟩
  intro n hn f σ F hi h hs hc hm
  exact hr hn f σ F hi h hs ((h.local_norms_iff_c0_continuous_mass hi hs).mpr ⟨hc,hm⟩)

/-! ## Continuity in C₀ with unit mass -/

theorem finite_rates_of_c0_mass (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousLandauC0 f → (∀ t, 0 ≤ t → (∫ v, f t v) = 1) →
      IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨K,hK,hr⟩ := finite_rates_of_local_norms a
  refine ⟨K,hK,?_⟩
  intro n hn f σ F hi h hs hc hm
  exact hr hn f σ F hi h hs ((h.local_norms_iff_c0_mass hi hs).mpr ⟨hc,hm⟩)

theorem uniform_rates_of_c0_mass (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousLandauC0 f → (∀ t, 0 ≤ t → (∫ v, f t v) = 1) →
      IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_local_norms a
  refine ⟨K,hK,d,hd,?_⟩
  intro n hn f σ F hi h hs hc hm
  exact hr hn f σ F hi h hs ((h.local_norms_iff_c0_mass hi hs).mpr ⟨hc,hm⟩)

/-! ## Common tails on finite intervals and unit mass -/

theorem finite_rates_of_tails_mass (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      UniformLandauTails f → (∀ t, 0 ≤ t → (∫ v, f t v) = 1) →
      IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨K,hK,hr⟩ := finite_rates_of_local_norms a
  refine ⟨K,hK,?_⟩
  intro n hn f σ F hi h hs hc hm
  exact hr hn f σ F hi h hs ((h.local_norms_iff_tails_mass hi hs).mpr ⟨hc,hm⟩)

theorem uniform_rates_of_tails_mass (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      UniformLandauTails f → (∀ t, 0 ≤ t → (∫ v, f t v) = 1) →
      IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_local_norms a
  refine ⟨K,hK,d,hd,?_⟩
  intro n hn f σ F hi h hs hc hm
  exact hr hn f σ F hi h hs ((h.local_norms_iff_tails_mass hi hs).mpr ⟨hc,hm⟩)

end FengWangKac
