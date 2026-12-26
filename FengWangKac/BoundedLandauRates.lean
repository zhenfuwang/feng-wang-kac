import FengWangKac.LocalLandauInputs
import FengWangKac.LocalLandauRelaxation
import FengWangKac.PreliminaryRates

/-!
# Both rates without an assumed moment bound

At positive times the one-particle law has unit mass. A widening
Gaussian yields the finite-time bounds, while the moment growth and
entropy estimates together produce the global moment bound.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure BoundedLandauInputs (a : InitialBounds) (K : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  hessian_trace : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)
  mass : ∀ t, 0 < t → (∫ v, u t v) = 1
  bounded : ∀ t, 0 ≤ t → ∀ v, u t v ≤ K

theorem BoundedLandauInputs.local_inputs {a : InitialBounds} {K : ℝ} {u : ℝ → Velocity → ℝ}
    (h : BoundedLandauInputs a K u) (hK : 0 < K) : LocalLandauInputs a u :=
  h.classical.choose_spec.local_landau_of_mass h.initial h.smooth h.hessian_trace hK h.bounded h.mass

theorem BoundedLandauInputs.uniform_moment (a : InitialBounds) {K : ℝ} (hK : 0 < K) (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ u, BoundedLandauInputs a K u →
      ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ M := by
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_local a hK k
  exact ⟨M,hM,fun u h => hm u (h.local_inputs hK) h.bounded⟩

theorem BoundedLandauInputs.preliminary (a : InitialBounds) {K : ℝ} (hK : 0 < K) :
    ∃ M > (0 : ℝ), ∀ u, BoundedLandauInputs a K u → PreliminaryInputs a K M u := by
  obtain ⟨M,hM,hm⟩ := BoundedLandauInputs.uniform_moment a hK 14
  refine ⟨M,hM,fun u h => ⟨h.initial,h.classical,h.smooth,h.hessian_trace,h.bounded,?_,?_⟩⟩
  · exact fun t ht => (hm u h t ht).1
  · exact fun t ht => (hm u h t ht).2

/-- Theorem 1.3 and Corollary 1.4 for the weak particle equation. -/
theorem finite_rates_of_bounded_landau (a : InitialBounds) {B : ℝ}
    (hB : 0 < B) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      BoundedLandauInputs a B f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨M,hM,hb⟩ := BoundedLandauInputs.preliminary a hB
  obtain ⟨K,hK,hr⟩ := finite_rates_of_preliminary a hB hM
  exact ⟨K,hK,fun {_} hn f F hf => hr hn f F (hb f hf)⟩

/-- Theorem 1.5 for the same solutions, uniformly in time. -/
theorem uniform_rates_of_bounded_landau (a : InitialBounds) {B : ℝ}
    (hB : 0 < B) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      BoundedLandauInputs a B f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨M,hM,hb⟩ := BoundedLandauInputs.preliminary a hB
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_preliminary a hB hM
  exact ⟨K,hK,d,hd,fun {_} hn f F hf => hr hn f F (hb f hf)⟩

end FengWangKac
