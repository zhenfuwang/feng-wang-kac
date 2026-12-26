import FengWangKac.MomentEntropyGrowth
import FengWangKac.PolynomialEntropy
import FengWangKac.FisherWeightedCeiling
import FengWangKac.BoundedLandauRates
import FengWangKac.LocalLandauFinite

/-!
# From one-particle Fisher information to both main estimates

First the weighted gradient argument gives a polynomial density
ceiling. The entropy argument then supplies a uniform high moment,
and a second use of the gradient estimate removes the polynomial
weight. All final constants are chosen from the initial parameters.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure FisherLandauInputs (a : InitialBounds) (u : ℝ → Velocity → ℝ)
    : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  upper : LocalGaussianUpper u
  hessian_trace : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)
  fisher : ∀ t, 0 < t → (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ a.I₀

theorem FisherLandauInputs.bounded (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ u, FisherLandauInputs a u → BoundedLandauInputs a K u := by
  let I := |a.I₀| + 1
  have hI : 0 < I := by unfold I; positivity
  obtain ⟨c,hc,hl⟩ := entropy_diffusion_lower (a.H₀ + log maxwellianScale + 3/2)
  obtain ⟨P,hP,hp⟩ := fisher_weighted_density_bound_of_local a hc hI
  obtain ⟨B,hB,hb⟩ := linear_moment_of_entropy a (by decide : 4 ≤ 100)
  obtain ⟨B',hB',hb'⟩ := linear_moment_of_entropy a (by decide : 4 ≤ 2 * 14)
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_polynomial a hP (by decide : 2 ≤ 14) hB hB'
  obtain ⟨K,hK,hk⟩ := fisher_density_bound_of_local a hc hM hI
  refine ⟨K,hK,?_⟩
  intro u hf
  have h := hf.classical.choose_spec.local_landau_of_local_upper hf.initial hf.smooth
    hf.hessian_trace hf.upper
  have h₁ (t : ℝ) (ht : 0 < t) := hl (u t) (h.positiveDensity t ht.le) (h.continuous t ht.le)
    (h.energy t ht.le) (h.entropy_integrable t ht.le) (h.entropy_le_initial t ht.le)
    (h.classical.choose_spec.coeff_integrable t ht)
  have h₂ (t : ℝ) (ht : 0 < t) : (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ I :=
    (hf.fisher t ht).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have h₃ := hp u h hf.hessian_trace h₁ h₂
  have h₄ := hm u h h₃ (hb u h) (hb' u h)
  exact ⟨h.initial,h.classical,h.smooth,hf.hessian_trace,fun t ht => h.mass t ht.le,
    hk u h hf.hessian_trace h₁ h₂ (by decide : 13 ≤ 14) fun t ht => (h₄ t ht.le).2⟩

/-- Theorem 1.3 and Corollary 1.4 for the weak particle equation. -/
theorem finite_rates_of_landau_fisher (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      FisherLandauInputs a f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨B,hB,hb⟩ := FisherLandauInputs.bounded a
  obtain ⟨K,hK,hr⟩ := finite_rates_of_bounded_landau a hB
  exact ⟨K,hK,fun {_} hn f F hf => hr hn f F (hb f hf)⟩

/-- Theorem 1.5 for the same solutions, uniformly in time. -/
theorem uniform_rates_of_landau_fisher (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      FisherLandauInputs a f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨B,hB,hb⟩ := FisherLandauInputs.bounded a
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_bounded_landau a hB
  exact ⟨K,hK,d,hd,fun {_} hn f F hf => hr hn f F (hb f hf)⟩

end FengWangKac
