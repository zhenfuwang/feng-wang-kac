import FengWangKac.PreliminaryGaussian
import FengWangKac.UpperProfile
import FengWangKac.BernsteinPropagation

/-!
# The two Gaussian bounds and the first logarithmic derivative

The uniform constants are chosen before the initial Hessian bound.
The constant for the upper Gaussian alone does not use either initial
derivative bound, by the delayed estimate.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac
namespace LocalLandauInputs

theorem uniform_profile_first (H I : ℝ) {L J : ℝ} (hL : 0 < L) (hJ : 0 < J) :
    ∃ l > (0 : ℝ), ∃ B > (0 : ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → GaussianProfile l B (u t) := by
  obtain ⟨A,hA,α,hα,hu⟩ := uniform_gaussian_upper_basic H I hL
  obtain ⟨l,hl,B,hB,hg⟩ := gaussian_profile_of_upper_first hJ hA hα
  refine ⟨l,hl,B,hB,?_⟩
  intro a hH hI h₀ h₁ u h
  exact hg h₁ u _ h.initial h.classical.choose_spec h.smooth
    h.score_continuous h.mass fun t ht => ae_of_all _ (hu hH.le hI.le h₀ u h t ht)

theorem gradient_first (H I : ℝ) {L J : ℝ} (hL : 0 < L) (hJ : 0 < J) :
    ∃ G > (0 : ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t →
        ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v := by
  obtain ⟨l,hl,B,hB,hp⟩ := uniform_profile_first H I hL hJ
  obtain ⟨G,hG,hg⟩ := log_gradient_of_gaussian_first J hl hB
  refine ⟨G,hG,?_⟩
  intro a hH hI h₀ h₁ u h
  exact hg h₁ u _ h.initial h.classical.choose_spec h.smooth h.score_continuous
    (hp hH hI h₀ h₁ u h)

end LocalLandauInputs

/-- The part of Proposition 1.6 up to order one. -/
theorem gaussian_and_gradient (H I : ℝ) {L J : ℝ} (hL : 0 < L) (hJ : 0 < J) :
    ∃ l > (0 : ℝ), ∃ B > (0 : ℝ), ∃ G > (0 : ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 ≤ t → ∀ v, l * exp (-B * ‖v‖ ^ 2) ≤ u t v ∧
        u t v ≤ B * exp (-l * ‖v‖ ^ 2) ∧ ‖logGradient (u t) v‖ ≤ G * bracket v := by
  obtain ⟨l,hl,B,hB,hp⟩ := LocalLandauInputs.uniform_profile_first H I hL hJ
  obtain ⟨G,hG,hg⟩ := LocalLandauInputs.gradient_first H I hL hJ
  refine ⟨l,hl,B,hB,G,hG,?_⟩
  intro a hH hI h₀ h₁ u σ hi hu hs hb t ht v
  have h := (hu.upper_trace hi hs hb).local_inputs
  obtain ⟨hlo,hup⟩ := (hp hH hI h₀ h₁ u h t ht).pointwise_bounds (h.continuous t ht) v
  exact ⟨hlo,hup,hg hH hI h₀ h₁ u h t ht v⟩

end FengWangKac
