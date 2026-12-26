import FengWangKac.LogarithmicPropagation
import FengWangKac.CurvatureInputs

/-!
# From a Gaussian profile to the one-particle estimates

The first and second logarithmic derivatives are continuous up to
the initial time. Their growth at positive times is a conclusion.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure SmoothLandauInputs (a : InitialBounds) (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  score_trace : ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ)
  hessian_trace : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)

structure GaussianInputs (a : InitialBounds) (l L : ℝ) (u : ℝ → Velocity → ℝ) : Prop extends
    SmoothLandauInputs a u where
  profile : ∀ t, 0 ≤ t → GaussianProfile l L (u t)

theorem GaussianInputs.classical_inputs (a : InitialBounds) {l L : ℝ} (hl : 0 < l) (hL : 0 < L) :
    ∃ G > (0 : ℝ), ∃ H > (0 : ℝ), ∀ u, GaussianInputs a l L u →
      ClassicalInputs a ⟨L,l,G,H,hL,hl⟩ u := by
  obtain ⟨G,hG,H,hH,hb⟩ := logarithmic_bounds_of_gaussian a hl hL
  refine ⟨G,hG,H,hH,fun u h => ?_⟩
  have hf := hb u _ h.initial h.classical.choose_spec h.smooth h.score_trace h.hessian_trace h.profile
  have hc : CurvatureInputs a ⟨L,l,H,hL,hl,hH.le⟩ u :=
    ⟨h.initial,h.classical,h.smooth,fun t ht => (h.profile t ht).upper,
      fun t ht => (hf t ht.le).hessian⟩
  exact ⟨h.initial,h.classical,h.smooth,hc.upper,fun t ht => hf t ht.le,hc.divergence⟩

end FengWangKac
