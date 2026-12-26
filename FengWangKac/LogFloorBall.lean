import FengWangKac.LogFloorQuotient
import FengWangKac.GaussianFloor

/-!
# A local positive lower bound from the iterated logarithm

The squared-denominator score is the squared derivative norm of
log (U - log f). A bound on this score compares U - log f along any
segment. The upper Gaussian envelope and unit mass supply a starting
point in a common bounded ball, giving a uniform floor on the unit ball.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {f : Velocity → ℝ} {U K α : ℝ}

theorem doubleLogScore_eq_norm_sq (hd : Differentiable ℝ (logDensity f))
    (v : Velocity) (hy : 0 < bernsteinY U f v) :
    doubleLogScore U f v = ‖fderiv ℝ (fun x => log (bernsteinY U f x)) v‖ ^ 2 := by
  have hY : Differentiable ℝ (bernsteinY U f) := hd.const_sub U
  have hn : ‖fderiv ℝ (bernsteinY U f) v‖ = ‖logGradient f v‖ := by
    have h := congrArg norm (gradient_bernsteinY U f v)
    simpa only [gradient, LinearIsometryEquiv.norm_map, norm_neg] using h
  rw [((hY v).hasFDerivAt.log hy.ne').fderiv, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hy).le, hn, inv_mul_eq_div, div_pow]
  rfl

/-- The logarithmic denominator grows at most exponentially in distance. -/
theorem bernsteinY_le_of_double_log (hd : Differentiable ℝ (logDensity f))
    (hy : ∀ x, 0 < bernsteinY U f x) (hb : ∀ x, doubleLogScore U f x ≤ K)
    (v w : Velocity) :
    bernsteinY U f v ≤ bernsteinY U f w * exp (√K * ‖v - w‖) := by
  let D (x : Velocity) := log (bernsteinY U f x)
  have hY : Differentiable ℝ (bernsteinY U f) := hd.const_sub U
  have hD : Differentiable ℝ D := hY.log fun x => (hy x).ne'
  have hnorm (x : Velocity) : ‖fderiv ℝ D x‖ ≤ √K := by
    rw [← sqrt_sq (norm_nonneg _)]
    exact sqrt_le_sqrt ((doubleLogScore_eq_norm_sq hd x (hy x)).symm.trans_le (hb x))
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hD x) (fun x _ => hnorm x) (mem_univ w) (mem_univ v)
  have hdiff : D v - D w ≤ √K * ‖v - w‖ := (le_abs_self _).trans h
  have he := exp_le_exp.mpr (sub_le_iff_le_add'.mp hdiff)
  unfold D at he
  rwa [exp_log (hy v), exp_add, exp_log (hy w)] at he

/-- A common lower bound before choosing the density. No lower envelope
or logarithmic Hessian bound enters the estimate. -/
theorem unitBall_floor_of_double_log (hα : 0 < α) (hK : 0 < K) (A U : ℝ) :
    ∃ d > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ v, 0 < f v) →
      (∫ v, f v) = 1 → (∀ᵐ v ∂volume, f v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      Differentiable ℝ (logDensity f) → (∀ v, 2 ≤ bernsteinY U f v) →
      (∀ v, doubleLogScore U f v ≤ K) → ∀ v, ‖v‖ ≤ 1 → d ≤ f v := by
  obtain ⟨R,_,hw⟩ := density_point_of_envelope ((gaussian_integrable_velocity hα).const_mul A)
  let B := U + log maxwellianScale + R ^ 2 / 2 + log 2
  refine ⟨exp (U - B * exp (√K * (1 + R))), exp_pos _, ?_⟩
  intro f hp hm hu hd hy hb v hv
  obtain ⟨w,hwr,hwf⟩ := hw f hm hu
  have hY (x) := zero_lt_two.trans_le (hy x)
  have hw' : bernsteinY U f w ≤ B := by
    have hl := log_le_log (half_pos (maxwellian_pos w)) hwf
    rw [log_div (maxwellian_pos w).ne' (by norm_num), log_maxwellian] at hl
    unfold bernsteinY B
    linarith only [hl, pow_le_pow_left₀ (norm_nonneg w) hwr 2]
  have hdist : ‖v - w‖ ≤ 1 + R := (norm_sub_le _ _).trans (add_le_add hv hwr)
  have hcomp : bernsteinY U f v ≤ B * exp (√K * (1 + R)) := by
    refine (bernsteinY_le_of_double_log hd hY hb v w).trans ?_
    exact mul_le_mul hw' (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist
      (sqrt_pos_of_pos hK).le)) (exp_pos _).le ((hY w).le.trans hw')
  rw [← Real.le_log_iff_exp_le (hp v)]
  unfold bernsteinY at hcomp
  linarith only [hcomp]

end FengWangKac
