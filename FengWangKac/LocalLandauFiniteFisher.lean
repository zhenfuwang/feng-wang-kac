import FengWangKac.LocalLandauFinite
import FengWangKac.LocalLandauFiniteBound
import FengWangKac.LocalLandauFiniteHardy

/-!
# Local Landau estimates from mass and Fisher information

The Fisher information need only be bounded on each finite time
interval. No pointwise ceiling, moment or lower estimate at positive
times is assumed.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac.IsClassicalLandauSolution
open FiniteCeiling

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {I : ℝ}

theorem local_bound_of_local_fisher
    (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hF : ∀ T, 0 < T → ∃ I : ℝ, ∀ t, 0 < t → t ≤ T →
      Integrable (fun v => ‖logGradient (f t) v‖ ^ 2 * f t v) ∧
      (∫ v, ‖logGradient (f t) v‖ ^ 2 * f t v) ≤ I) :
    ∀ T, 0 < T → ∃ K, ∀ t, 0 ≤ t → t ≤ T → ∀ v, f t v ≤ K := by
  refine FiniteCeiling.bounded h hi hs hh (fun T hT => ?_)
  obtain ⟨B,hB⟩ := hF T hT
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun t ht htT => ?_⟩
  obtain ⟨hint,hb⟩ := hB t ht htT
  have hn := h.nonneg t ht.le
  have hmass := hm t ht
  have hdiff := (h.space t ht).differentiable (by simp)
  exact ⟨hdiff.continuous,hn,hmass,hardy_nonnegative hdiff hn
    (Integrable.of_integral_ne_zero (hmass.trans_ne one_ne_zero)) hint (hb.trans (le_max_right _ _))⟩

theorem local_upper_of_local_fisher
    (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hF : ∀ T, 0 < T → ∃ I : ℝ, ∀ t, 0 < t → t ≤ T →
      Integrable (fun v => ‖logGradient (f t) v‖ ^ 2 * f t v) ∧
      (∫ v, ‖logGradient (f t) v‖ ^ 2 * f t v) ≤ I) : LocalGaussianUpper f :=
  h.local_upper_of_local_bound hi hm (h.local_bound_of_local_fisher hi hs hh hm hF)

theorem local_landau_of_local_fisher
    (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hF : ∀ T, 0 < T → ∃ I : ℝ, ∀ t, 0 < t → t ≤ T →
      Integrable (fun v => ‖logGradient (f t) v‖ ^ 2 * f t v) ∧
      (∫ v, ‖logGradient (f t) v‖ ^ 2 * f t v) ≤ I) : LocalLandauInputs a f :=
  h.local_landau_of_local_upper hi hs hh (h.local_upper_of_local_fisher hi hs hh hm hF)

theorem local_landau_of_fisher
    (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hF : ∀ t, 0 < t →
      Integrable (fun v => ‖logGradient (f t) v‖ ^ 2 * f t v) ∧
      (∫ v, ‖logGradient (f t) v‖ ^ 2 * f t v) ≤ I) : LocalLandauInputs a f :=
  h.local_landau_of_local_fisher hi hs hh hm (fun _ _ => ⟨I,fun t ht _ => hF t ht⟩)

end FengWangKac.IsClassicalLandauSolution
