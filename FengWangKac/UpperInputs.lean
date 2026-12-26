import FengWangKac.GaussianInputs
import FengWangKac.UpperProfile
import FengWangKac.ScoreTrace
import FengWangKac.WeakTimeMass

/-!
# Propagation of both Gaussian bounds and logarithmic derivatives

The upper estimate is the only quantitative positive-time input.
Mass conservation, continuity of the initial score and the lower
Gaussian are proved before either logarithmic growth estimate is used.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure UpperInputs (a : InitialBounds) (A α : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  hessian_trace : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)
  upper : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ A * exp (-α * ‖v‖ ^ 2)

namespace UpperInputs

variable {a : InitialBounds} {A α : ℝ} {u : ℝ → Velocity → ℝ}

theorem score_trace (h : UpperInputs a A α u) (hA : 0 < A) (hα : 0 < α) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hs := h.classical.choose_spec
  have hp := hs.positive h.initial hA hα h.upper
  refine continuousOn_logGradient_of_continuous_hessian hp hs.continuous ?_ ?_ h.hessian_trace
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact h.initial.log_diff
    · exact ((hs.space t ht).differentiable (by simp)).log fun v => (hp t ht.le v).ne'
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact h.initial.gradient_diff
    · exact (contDiff_logGradient (hp t ht.le) (hs.space t ht)).differentiable le_rfl

theorem gaussian_inputs (a : InitialBounds) (hA : 0 < A) (hα : 0 < α) :
    ∃ l > (0 : ℝ), ∃ L > (0 : ℝ), ∀ u, UpperInputs a A α u → GaussianInputs a l L u := by
  obtain ⟨l,hl,L,hL,hg⟩ := gaussian_profile_of_upper a hA hα
  refine ⟨l,hl,L,hL,fun u h => ?_⟩
  have hs := h.classical.choose_spec
  have hm := hs.mass_of_upper h.initial h.smooth hA hα h.upper
  have hc := h.score_trace hA hα
  exact ⟨⟨h.initial,h.classical,h.smooth,hc,h.hessian_trace⟩,
    hg u _ h.initial hs h.smooth hc hm h.upper⟩

/-- Proposition 1.6 with a common pair of constants for all four estimates. -/
theorem logarithmic_growth (a : InitialBounds) (hA : 0 < A) (hα : 0 < α) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u, UpperInputs a A α u →
      ∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ u t v ∧
        u t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (u t) v‖ ≤ C * bracket v ∧
        ‖logHessian (u t) v‖ ≤ C * bracket v ^ 2 := by
  obtain ⟨l,hl,L,hL,hg⟩ := gaussian_inputs a hA hα
  obtain ⟨G,_,H,_,hb⟩ := logarithmic_bounds_of_gaussian a hl hL
  let C := max L (max G H)
  have hLC : L ≤ C := le_max_left _ _
  refine ⟨l,hl,C,hL.trans_le hLC,?_⟩
  intro u h t ht v
  have hu := hg u h
  have hh := hb u _ hu.initial hu.classical.choose_spec hu.smooth hu.score_trace
    hu.hessian_trace hu.profile t ht
  have hc : Continuous (u t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact h.initial.continuous
    · exact (h.classical.choose_spec.space t ht).continuous
  obtain ⟨hlo,hup⟩ := (hu.profile t ht).pointwise_bounds hc v
  refine ⟨le_trans ?_ hlo, hup.trans ?_,(hh.gradient v).trans ?_,(hh.hessian v).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hLC) (sq_nonneg _))) hl.le
  · exact mul_le_mul_of_nonneg_right hLC (exp_pos _).le
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (bracket_pos v).le
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)

end UpperInputs
end FengWangKac
