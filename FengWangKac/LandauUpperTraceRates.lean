import FengWangKac.LandauUniformProfile
import FengWangKac.LandauUpperTraceLocal
import FengWangKac.BoundedParticleRates
import FengWangKac.CurvatureInputs

/-!
# Both rates with a one-sided initial Hessian bound

The only quantitative control near the initial time beyond Assumption
1.2 is an upper estimate on the normalized second derivative on each
velocity ball. The time windows and the local L¹ and L∞ bounds can
depend on the trajectory. All final constants depend on the initial
parameters alone.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

namespace LandauUpperTrace

theorem uniform_estimates (a : InitialBounds) :
    ∃ l > (0 : ℝ), ∃ L > (0 : ℝ), ∃ G > (0 : ℝ), ∃ H > (0 : ℝ),
      ∀ u, LandauUpperTrace a u → ∀ t, 0 ≤ t →
        GaussianProfile l L (u t) ∧ FluxBounds (u t) G H := by
  obtain ⟨l,hl,L,hL,hg⟩ := LocalLandauInputs.uniform_profile a
  obtain ⟨G,hG,hgrad⟩ := log_gradient_of_gaussian a hl hL
  obtain ⟨B,hB,hH⟩ := hessian_ratio_of_gaussian_trace hl hL hG.le (initialRatioBound_pos a).le
  refine ⟨l,hl,L,hL,G,hG,√B + G^2,by positivity,?_⟩
  intro u h t ht
  have hp := hg u h.local_inputs
  have hf := h.classical.choose_spec
  have h₁ := hgrad u _ h.initial hf h.smooth h.score hp
  have h₂ := hH u _ hf h.smooth h.trace (fun v => (h.initial.ratio_lt v).le) hp h₁ t ht
  exact ⟨hp t ht,hG.le,by positivity,h.gradient_diff t ht,h₁ t ht,fun v =>
    Higher.logHessian_bound_of_ratio (h.pos t ht) (h.log_diff t ht) (h.gradient_diff t ht)
      (h₁ t ht v) (h₂ v)⟩

theorem classical_inputs (a : InitialBounds) :
    ∃ b : LandauBounds, ∀ u, LandauUpperTrace a u → ClassicalInputs a b u := by
  obtain ⟨l,hl,L,hL,G,_,H,hH,hb⟩ := uniform_estimates a
  refine ⟨⟨L,l,G,H,hL,hl⟩,fun u h => ?_⟩
  have hc : CurvatureInputs a ⟨L,l,H,hL,hl,hH.le⟩ u :=
    ⟨h.initial,h.classical,h.smooth,fun t ht => (hb u h t ht).1.upper,
      fun t ht => (hb u h t ht.le).2.hessian⟩
  exact ⟨h.initial,h.classical,h.smooth,hc.upper,
    fun t ht => (hb u h t ht.le).2,hc.divergence⟩

end LandauUpperTrace

/-- Theorem 1.3 and Corollary 1.4 for the weak particle equation. -/
theorem finite_rates_of_upper_trace (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      LandauUpperTrace a f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨b,hb⟩ := LandauUpperTrace.classical_inputs a
  obtain ⟨K,hK,hr⟩ := finite_rates_of_classical_solution a b
  exact ⟨K,hK,fun {_} hn f F hf => hr hn f F (hb f hf)⟩

/-- Theorem 1.5 for the same solutions, uniformly in time. -/
theorem uniform_rates_of_upper_trace (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      LandauUpperTrace a f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨b,hb⟩ := LandauUpperTrace.classical_inputs a
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_classical_solution a b
  exact ⟨K,hK,d,hd,fun {_} hn f F hf => hr hn f F (hb f hf)⟩

end FengWangKac
