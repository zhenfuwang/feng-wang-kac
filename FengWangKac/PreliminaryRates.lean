import FengWangKac.MomentQuadraticGaussian
import FengWangKac.KacProductComparison
import FengWangKac.UpperRates

/-!
# Main estimates from the preliminary bounds

The density bound and one moment suffice on the one-particle side.
For the master equation the particle count may occur in the Fisher
bound. The estimates do not require the bound as an explicit constant,
a choice of score or any entropy production hypothesis.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure PreliminaryInputs (a : InitialBounds) (K M : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  hessian_trace : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)
  bounded : ∀ t, 0 ≤ t → ∀ v, u t v ≤ K
  integrable : ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 14 * u t v)
  moment : ∀ t, 0 ≤ t → (∫ v, bracket v ^ 14 * u t v) ≤ M

theorem PreliminaryInputs.upper_inputs (a : InitialBounds) {K M : ℝ}
    (hK : 0 < K) (hM : 0 < M) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∀ u, PreliminaryInputs a K M u → UpperInputs a A α u := by
  obtain ⟨A,hA,α,hα,h⟩ := gaussian_upper_of_bounded_moment a hK hM (le_refl 14)
  refine ⟨A,hA,α,hα,fun u hu => ⟨hu.initial,hu.classical,hu.smooth,hu.hessian_trace,?_⟩⟩
  intro t ht
  exact ae_of_all _ (h u _ hu.initial hu.classical.choose_spec hu.smooth hu.hessian_trace
    hu.bounded hu.integrable hu.moment t ht)

/-- Theorem 1.3 and Corollary 1.4 without a separate score parameter. -/
theorem finite_rates_of_preliminary (a : InitialBounds) {B M : ℝ}
    (hB : 0 < B) (hM : 0 < M) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      PreliminaryInputs a B M f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F → UniformParticleFisher F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨P,hP,α,hα,hp⟩ := PreliminaryInputs.upper_inputs a hB hM
  obtain ⟨K,hK,hr⟩ := finite_rates_of_upper a hP hα
  refine ⟨K,hK,?_⟩
  intro n hn f F hf hF hi hw hI
  obtain ⟨A,hA⟩ := hI.entropy_inputs_of_unique hn hF hw hf.initial hi
  exact hr hn f F A (hp f hf) hA

/-- Theorem 1.5 for the same solutions, uniformly in time. -/
theorem uniform_rates_of_preliminary (a : InitialBounds) {B M : ℝ}
    (hB : 0 < B) (hM : 0 < M) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      PreliminaryInputs a B M f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F → UniformParticleFisher F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨P,hP,α,hα,hp⟩ := PreliminaryInputs.upper_inputs a hB hM
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_upper a hP hα
  refine ⟨K,hK,d,hd,?_⟩
  intro n hn f F hf hF hi hw hI
  obtain ⟨A,hA⟩ := hI.entropy_inputs_of_unique hn hF hw hf.initial hi
  exact hr hn f F A (hp f hf) hA

end FengWangKac
