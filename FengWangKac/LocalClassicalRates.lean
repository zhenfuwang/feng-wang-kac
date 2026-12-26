import FengWangKac.FisherLandauRates
import FengWangKac.FisherMonotonicity
import FengWangKac.LocalLandauFiniteFisher

/-!
# Rates from Landau estimates on bounded time intervals

A local upper envelope and an initial Hessian trace suffice for the
classical flow. The Fisher bound, all uniform estimates and both
particle rates follow with constants fixed by the initial data.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure LocalClassicalData (a : InitialBounds) (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  upper : LocalGaussianUpper u
  hessian_trace : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)

namespace LocalClassicalData

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem fisher (h : LocalClassicalData a u) : FisherLandauInputs a u := by
  have hf := h.classical.choose_spec.local_landau_of_local_upper
    h.initial h.smooth h.hessian_trace h.upper
  exact ⟨h.initial,h.classical,h.smooth,h.upper,h.hessian_trace,
    fun t ht => hf.fisher_le_initial t ht.le⟩

theorem of_local_bound (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, u t v) = 1)
    (hb : ∀ T : ℝ, 0 < T → ∃ K, ∀ t, 0 ≤ t → t ≤ T → ∀ v, u t v ≤ K) :
    LocalClassicalData a u :=
  ⟨hi,⟨σ,h⟩,hs,h.local_upper_of_local_bound hi hm hb,hh⟩

theorem of_local_fisher (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, u t v) = 1)
    (hF : ∀ T, 0 < T → ∃ I : ℝ, ∀ t, 0 < t → t ≤ T →
      Integrable (fun v => ‖logGradient (u t) v‖ ^ 2 * u t v) ∧
      (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ I) :
    LocalClassicalData a u :=
  ⟨hi,⟨σ,h⟩,hs,h.local_upper_of_local_fisher hi hs hh hm hF,hh⟩

end LocalClassicalData

/-- Theorem 1.3 and Corollary 1.4 for the weak particle equation. -/
theorem finite_rates_of_local_classical (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      LocalClassicalData a f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨K,hK,hr⟩ := finite_rates_of_landau_fisher a
  exact ⟨K,hK,fun {_} hn f F hf => hr hn f F hf.fisher⟩

/-- Theorem 1.5 for the same solutions, uniformly in time. -/
theorem uniform_rates_of_local_classical (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      LocalClassicalData a f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_landau_fisher a
  exact ⟨K,hK,d,hd,fun {_} hn f F hf => hr hn f F hf.fisher⟩

end FengWangKac
