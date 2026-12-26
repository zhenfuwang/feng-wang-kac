import FengWangKac.GroundStateVariance
import FengWangKac.GroundStateDrift
import FengWangKac.GroundStateEntropy
import FengWangKac.GaussianPoincare
import FengWangKac.ClassicalEstimates

/-!
# Maxwellian relative entropy and relative Fisher information

This argument uses the ground state transform and a Gaussian Poincaré
inequality. The constant is uniform over the Gaussian class. A score
bound gives integrability of the Fisher density and does not enter
the constant.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac
open GroundState

/-- The transformed Dirichlet integral controls the weighted distance. -/
theorem GroundState.weighted_le_dirichlet {g : Velocity → ℝ}
    (hg : ContDiff ℝ 1 g) (hp : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun x => g x ^ 2 * maxwellian x))
    (h₂ : (∫ x, g x ^ 2 * maxwellian x) = 1)
    (hw : Integrable (fun v => bracket v ^ 2 * deviation g v))
    (hD : Integrable (dirichlet g)) :
    (∫ v, bracket v ^ 2 * deviation g v) ≤ (7 * (π / 2) ^ 2 + 4) * ∫ v, dirichlet g v := by
  obtain ⟨ih,hh⟩ := deviation_le_variance hg.continuous hp hi h₂
  have hv : (∫ v, deviation g v) ≤ (π / 2) ^ 2 * ∫ v, dirichlet g v :=
    hh.trans (maxwellian_poincare g hg hD)
  refine (weighted_deviation (hg.differentiable le_rfl) ih hw hD).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) le_rfl

/-- A slice-wise estimate requiring only integrability of the relative
Fisher density beyond the profile and differentiability assumptions. -/
theorem entropy_le_fisher_of_integrable {l L : ℝ} {f : Velocity → ℝ}
    (hl : 0 < l) (hL : 0 < L) (hg : GaussianProfile l L f) (hf : ContDiff ℝ 1 f)
    (hi : Integrable (fun v => ‖logGradient (fun x => f x / maxwellian x) v‖ ^ 2 * f v)) :
    velocityEntropy f maxwellian ≤ entropyFactor l L * (7 * (π / 2) ^ 2 + 4) / 4 *
      ∫ v, ‖logGradient (fun x => f x / maxwellian x) v‖ ^ 2 * f v := by
  have he : (fun x => groundState f x ^ 2 * maxwellian x) = f := funext (square hg.pos)
  have hD : dirichlet (groundState f) = fun v =>
      ‖logGradient (fun x => f x / maxwellian x) v‖ ^ 2 * f v / 4 :=
    funext (fisher_eq hf hg.pos)
  have hs := weighted_le_dirichlet (smooth hf hg.pos) (fun v => (pos hg.pos v).le)
    (by rw [he]; exact hg.integrable) (by rw [he]; exact hg.mass)
    (weighted_integrable hl hL hg hf) (by rw [hD]; exact hi.div_const _)
  apply (entropy_le_weighted hl hL hg hf).trans
  apply (mul_le_mul_of_nonneg_left hs (entropyFactor_pos l hL).le).trans_eq
  rw [hD,integral_div]
  ring

/-- The Gaussian profile determines the constant before the choice of
density, logarithmic gradient bound or observation time. -/
theorem entropy_le_fisher_of_gaussian {l L : ℝ} (hl : 0 < l) (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∀ f, GaussianProfile l L f → ContDiff ℝ 1 f →
      ∀ G : ℝ, (∀ v, ‖logGradient f v‖ ≤ G * bracket v) →
      velocityEntropy f maxwellian ≤ C *
        ∫ v, ‖logGradient (fun x => f x / maxwellian x) v‖ ^ 2 * f v := by
  have := entropyFactor_pos l hL
  refine ⟨entropyFactor l L * (7 * (π / 2) ^ 2 + 4) / 4, by positivity, ?_⟩
  intro f hg hf G hs
  exact entropy_le_fisher_of_integrable hl hL hg hf (fisher_integrable hf hg hl hL hs)

/-- The uniform estimate for positive times along a classical solution. -/
theorem ClassicalInputs.entropy_le_fisher (a : InitialBounds) (b : LandauBounds) :
    ∃ C > (0 : ℝ), ∀ u, ClassicalInputs a b u → ∀ t, 0 < t →
      velocityEntropy (u t) maxwellian ≤ C *
        ∫ v, ‖logGradient (fun x => u t x / maxwellian x) v‖ ^ 2 * u t v := by
  obtain ⟨l,hl,L,hL,hp⟩ := ClassicalInputs.profiles a b
  obtain ⟨C,hC,h⟩ := entropy_le_fisher_of_gaussian hl hL
  refine ⟨C,hC,?_⟩
  intro u hu t ht
  exact h (u t) (hp u hu t ht.le) ((hu.space t ht).of_le (by simp)) b.G (hu.flux t ht).gradient

end FengWangKac
