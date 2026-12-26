import FengWangKac.InitialHessianBound
import FengWangKac.LandauUpperTraceRates

/-!
# The Landau estimates and both rates from finite-interval norm bounds

The continuum assumptions are the initial data, the classical equation,
positive-time smoothness and local boundedness in L¹ and L∞. The
finite-interval bounds need no prescribed growth. No initial trace of
a derivative or positive-time information estimate is an input.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-- Proposition 1.6 with a common pair of constants. -/
theorem logarithmic_growth_of_local_norms (a : InitialBounds) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau u →
      ∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ u t v ∧
        u t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (u t) v‖ ≤ C * bracket v ∧
        ‖logHessian (u t) v‖ ≤ C * bracket v ^ 2 := by
  obtain ⟨l,hl,L,hL,G,_,H,_,hg⟩ := LandauUpperTrace.uniform_estimates a
  let C := max L (max G H)
  have hLC : L ≤ C := le_max_left _ _
  refine ⟨l,hl,C,hL.trans_le hLC,?_⟩
  intro u σ hi h hs hb t ht v
  have hf := h.upper_trace hi hs hb
  obtain ⟨hp,hh⟩ := hg u hf t ht
  obtain ⟨hlo,hup⟩ := hp.pointwise_bounds (hf.local_inputs.continuous t ht) v
  refine ⟨le_trans ?_ hlo, hup.trans ?_,(hh.gradient v).trans ?_,(hh.hessian v).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hLC) (sq_nonneg _))) hl.le
  · exact mul_le_mul_of_nonneg_right hLC (exp_pos _).le
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (bracket_pos v).le
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)

/-- Theorem 1.3 and Corollary 1.4 for the weak particle equation. -/
theorem finite_rates_of_local_norms (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      ∀ t : ℝ, 0 ≤ t →
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
          2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨K,hK,hr⟩ := finite_rates_of_upper_trace a
  exact ⟨K,hK,fun {_} hn f _ F hi h hs hb => hr hn f F (h.upper_trace hi hs hb)⟩

/-- Theorem 1.5 for the same solutions, uniformly in time. -/
theorem uniform_rates_of_local_norms (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → UniqueWeakKacFrom F →
      sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
        K * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
      ∀ {m : ℕ}, 0 < m → ∀ hmn : m ≤ n,
        sSup ((fun t => ∫ x, |marginalDensity hmn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
          K * √(m : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K,hK,d,hd,hr⟩ := uniform_rates_of_upper_trace a
  exact ⟨K,hK,d,hd,fun {_} hn f _ F hi h hs hb => hr hn f F (h.upper_trace hi hs hb)⟩

end FengWangKac
