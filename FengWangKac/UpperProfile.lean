import FengWangKac.LogFloorEnvelope
import FengWangKac.LogarithmicPropagation

/-!
# The lower Gaussian and logarithmic estimates from the upper envelope

First apply the squared-denominator estimate on a ball. Exterior
comparison gives the lower Gaussian on the whole velocity space.
This precedes the two derivative estimates of Proposition 1.6.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

theorem gaussian_profile_of_upper_first {J : ℝ} (hJ : 0 < J) {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ l > (0 : ℝ), ∃ L > (0 : ℝ), ∀ {a : InitialBounds}, a.L₁ = J →
      ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → (∫ v, u t v) = 1) →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      ∀ t, 0 ≤ t → GaussianProfile l L (u t) := by
  obtain ⟨d,hd,hball⟩ := unitBall_floor_of_upper_first J hA hα
  obtain ⟨C,hC,c,hc,hcoeff⟩ := landau_coefficients_of_gaussian hA hα
  let D := min d (exp (-log maxwellianScale - 3 / 2 - 8 * J))
  let B := 2 * J + 3 * C / c
  have hD : 0 < D := lt_min hd (exp_pos _)
  have hstart : 2 * J < B := lt_add_of_pos_right _ (by positivity)
  have hB : 0 < B := (mul_pos zero_lt_two hJ).trans hstart
  have hbc : 3 * C < B * c := by
    unfold B
    rw [add_mul, div_mul_cancel₀ _ hc.ne']
    exact lt_add_of_pos_left _ (mul_pos (mul_pos zero_lt_two hJ) hc)
  refine ⟨min D α, lt_min hD hα, max B A, hB.trans_le (le_max_left _ _), ?_⟩
  intro a heq
  subst J
  intro u σ hi hσ hs hscore hm hu
  have hp := hσ.positive hi hA hα hu
  have hl : ∀ t, 0 ≤ t → ∀ v, D * exp (-B * ‖v‖ ^ 2) ≤ u t v := by
    apply hσ.stationary_gaussian_lower (hcoeff u σ hσ hm hu) hD hB hbc
    · intro v
      exact le_trans (mul_le_mul (min_le_right _ _) (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hstart.le) (sq_nonneg _))) (exp_pos _).le
        (exp_pos _).le) (hi.gaussian_lower v)
    · intro t ht v hv
      exact (min_le_left _ _).trans (hball rfl u σ hi hσ hs hscore hm hu t ht v hv)
  intro t ht
  refine ⟨⟨hp t ht,hm t ht⟩, ?_, ?_⟩
  · filter_upwards with v
    exact le_trans (mul_le_mul (min_le_left _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _)))
      (exp_pos _).le hD.le) (hl t ht v)
  · filter_upwards [hu t ht] with v hv
    exact hv.trans (mul_le_mul (le_max_right _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _)))
      (exp_pos _).le (hA.le.trans (le_max_right _ _)))

theorem gaussian_profile_of_upper (a : InitialBounds) {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ l > (0 : ℝ), ∃ L > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → (∫ v, u t v) = 1) →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      ∀ t, 0 ≤ t → GaussianProfile l L (u t) := by
  obtain ⟨l,hl,L,hL,h⟩ := gaussian_profile_of_upper_first a.gradient_pos hA hα
  exact ⟨l,hl,L,hL,h rfl⟩

end FengWangKac
