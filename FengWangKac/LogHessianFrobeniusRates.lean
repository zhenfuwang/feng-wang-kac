import FengWangKac.LogHessianFrobenius
import FengWangKac.MassFisherRates

/-!
# Proposition 1.6 with the Euclidean norm on the full derivative tensor

The lower Gaussian, upper Gaussian, gradient and Frobenius norm of the
logarithmic Hessian use a common pair of constants. The factor √3 is
absorbed into the larger constant once, independently of time.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ContDiff

namespace FengWangKac

theorem logarithmic_growth_frobenius_of_local_norms (a : InitialBounds) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau u →
      ∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ u t v ∧
        u t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (u t) v‖ ≤ C * bracket v ∧
        √(hessianSquare (logDensity (u t)) v) ≤ C * bracket v ^ 2 := by
  obtain ⟨c,hc,C,hC,hg⟩ := logarithmic_growth_of_local_norms a
  let B := max C (√3 * C)
  have hCB : C ≤ B := le_max_left _ _
  refine ⟨c,hc,B,hC.trans_le hCB,?_⟩
  intro u σ hi h hs hb t ht v
  obtain ⟨hl,hu,hg',hh⟩ := hg u σ hi h hs hb t ht v
  have hd : DifferentiableAt ℝ (logGradient (u t)) v := by
    rcases ht.eq_or_lt with rfl|ht
    · exact hi.gradient_diff _
    have hp (w) : 0 < u t w :=
      (mul_pos hc (exp_pos _)).trans_le (hg u σ hi h hs hb t ht.le w).1
    exact (contDiff_logGradient hp (h.space t ht)).differentiable le_rfl _
  refine ⟨le_trans ?_ hl,hu.trans ?_,hg'.trans ?_,(logHessian_frobenius_le_norm hd).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hCB) (sq_nonneg _))) hc.le
  · exact mul_le_mul_of_nonneg_right hCB (exp_pos _).le
  · exact mul_le_mul_of_nonneg_right hCB (bracket_pos v).le
  · refine (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem logarithmic_growth_frobenius_of_mass_fisher (a : InitialBounds) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, u t v) = 1) → LocallyBoundedFisher u →
      ∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ u t v ∧
        u t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (u t) v‖ ≤ C * bracket v ∧
        √(hessianSquare (logDensity (u t)) v) ≤ C * bracket v ^ 2 := by
  obtain ⟨c,hc,C,hC,hg⟩ := logarithmic_growth_frobenius_of_local_norms a
  refine ⟨c,hc,C,hC,?_⟩
  intro u σ hi h hs hm hF
  exact hg u σ hi h hs (h.local_norms_of_mass_fisher hi hs hm hF)

end FengWangKac
