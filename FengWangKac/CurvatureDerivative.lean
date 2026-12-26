import FengWangKac.HessianFluxBound

/-!
# A Gaussian envelope for the ordinary gradient

Only a bound for each fixed time slice is needed to transfer a
derivative under the convolution. The prefactor may depend on the
score at the origin. The Gaussian exponent is shared with the density.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

theorem LogCurvature.gaussian_derivative {f : Velocity → ℝ} {H K a : ℝ}
    (h : LogCurvature f H) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ w, 0 < f w) :
    ∃ M b, FluxWeight f M b ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-b * ‖w‖ ^ 2) := by
  have ha : 0 < a / 3 := div_pos hw.pos (by norm_num)
  let M := K * exp (a / 3) / (a / 3)
  let b := 2 * (a / 3)
  have he : FluxWeight f M b := by
    refine FluxWeight.of_gaussian hw.measurable hw.nonneg ha ?_
    filter_upwards [hw.bound] with w hle
    rw [show 3 * (a / 3) = a by ring]
    exact le_trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (bracket_ge_one w))) hle
  let D := ‖logGradient f 0‖ + 2 * H
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (mul_nonneg zero_le_two h.nonneg)
  refine ⟨M,b,he,D * M,mul_nonneg hD he.nonneg,fun w => ?_⟩
  have hc : Continuous (fun x : Velocity => f x * bracket x ^ 2) := by
    simp only [bracket_sq]
    exact hd.continuous.mul (continuous_const.add (continuous_norm.pow 2))
  have hb := hw.with_second_moment.pointwise_bound hc w
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)] at hb
  have hi : ‖gradient f w‖ = ‖fderiv ℝ f w‖ := (toDual ℝ Velocity).symm.norm_map _
  rw [← hi, gradient_eq_density_smul_logGradient hd hp, norm_smul, mul_assoc D M]
  refine (mul_le_mul_of_nonneg_left (h.cubic w) (norm_nonneg _)).trans ?_
  have h₄ : bracket w ^ 3 ≤ bracket w ^ 2 * bracket w ^ 2 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (bracket_ge_one w) (by decide)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hD
  exact le_trans (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _)) (by rwa [← mul_assoc])

end FengWangKac
