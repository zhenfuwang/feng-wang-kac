import FengWangKac.HigherPropagation
import FengWangKac.HigherConversion
import FengWangKac.BernsteinPropagation
import FengWangKac.SpatialProfile

/-!
# Both logarithmic derivative estimates of Proposition 1.6

For a common Gaussian profile the constants are uniform in the
trajectory and in time. The initial logarithmic derivatives enter
through their traces and the bounds in Assumption 1.2.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac

theorem logarithmic_bounds_of_gaussian (a : InitialBounds) {l L : ℝ}
    (hl : 0 < l) (hL : 0 < L) :
    ∃ G > (0 : ℝ), ∃ H > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → GaussianProfile l L (u t)) →
      ∀ t, 0 ≤ t → FluxBounds (u t) G H := by
  obtain ⟨G,hG,hg⟩ := log_gradient_of_gaussian a hl hL
  obtain ⟨K,hK,hk⟩ := hessian_ratio_of_gaussian hl hL hG.le
    (I := 3 * (a.L₂ + a.L₁ ^ 2) ^ 2) (by positivity)
  refine ⟨G,hG,√K + G ^ 2,by positivity,?_⟩
  intro u σ hi hu hs h₁ h₂ hp t ht
  have hg' := hg u σ hi hu hs h₁ hp
  have hc := hi.continuousOn_hessianRatio hs (fun s h => (hp s h.le).pos) h₁ h₂
  have hb := hk u σ hu hs h₁ hc hi.hessianRatio_bound hp hg' t ht
  have hd : Differentiable ℝ (logDensity (u t)) ∧ Differentiable ℝ (logGradient (u t)) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨hi.log_diff,hi.gradient_diff⟩
    · exact ⟨((hu.space t ht).differentiable (by simp)).log fun v => ((hp t ht.le).pos v).ne',
        (contDiff_logGradient (hp t ht.le).pos (hu.space t ht)).differentiable le_rfl⟩
  exact ⟨hG.le,by positivity,hd.2,hg' t ht,fun v =>
    Higher.logHessian_bound_of_ratio (hp t ht).pos hd.1 hd.2 (hg' t ht v) (hb v)⟩

end FengWangKac
