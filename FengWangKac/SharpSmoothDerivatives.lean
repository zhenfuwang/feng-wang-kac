import FengWangKac.SharpSmoothProfile
import FengWangKac.Defect
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Pointwise derivative bounds before smoothing

The gradient of the density is differentiable even if the second
derivative is discontinuous. Its derivative may be integrated against
the bump by the local dominated derivative theorem.
-/

noncomputable section
open MeasureTheory Real Filter Set InnerProductSpace Metric
open scoped Topology ContDiff

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {l L h G H : ℝ}

theorem gradient_diff (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) : Differentiable ℝ (gradient f) := by
  have he : gradient f = f • logGradient f :=
    funext (gradient_eq_density_smul_logGradient hd hp)
  rw [he]
  exact hd.smul hb.diff

theorem density_contDiff (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_fderiv.mpr ⟨hd,?_⟩
  simpa only [Function.comp_def,gradient,LinearIsometryEquiv.apply_symm_apply]
    using (toDual ℝ Velocity).continuous.comp (gradient_diff hd hp hb).continuous

theorem density_gradient (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (v : Velocity) :
    ‖gradient f v‖ ≤ f v * (G * bracket v) := by
  rw [gradient_eq_density_smul_logGradient hd hp,norm_smul,Real.norm_of_nonneg (hp v).le]
  exact mul_le_mul_of_nonneg_left (hb.gradient v) (hp v).le

theorem density_hessian (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (v : Velocity) :
    ‖fderiv ℝ (gradient f) v‖ ≤ f v * ((H+G^2)*bracket v^2) := by
  have he : gradient f = f • logGradient f :=
    funext (gradient_eq_density_smul_logGradient hd hp)
  have hdf : ‖fderiv ℝ f v‖ ≤ f v * (G * bracket v) := by
    have he' : ‖gradient f v‖ = ‖fderiv ℝ f v‖ := (toDual ℝ Velocity).symm.norm_map _
    rw [← he']
    exact density_gradient hd hp hb v
  rw [he,fderiv_smul (hd v) (hb.diff v)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (hp v).le, ContinuousLinearMap.norm_smulRight_apply]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb.hessian v) (hp v).le)
    (mul_le_mul hdf (hb.gradient v) (norm_nonneg _) ((norm_nonneg _).trans hdf))).trans_eq ?_
  ring

theorem smooth_hessian (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    fderiv ℝ (gradient (smooth h f)) v = smooth h (fderiv ℝ (gradient f)) v := by
  rw [gradient_smooth (density_contDiff hd hp hb) hh]
  have hg := gradient_diff hd hp hb
  obtain ⟨C,hC⟩ := (isCompact_closedBall v 2).exists_bound_of_continuousOn
    (hd.continuous.continuousOn)
  have hA : 0 ≤ H + G ^ 2 := add_nonneg hb.hessian_nonneg (sq_nonneg _)
  refine HasFDerivAt.fderiv ?_
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w y => kernel y • gradient f (w-h • y))
    (F' := fun w y => kernel y • fderiv ℝ (gradient f) (w-h • y))
    zero_lt_one (Eventually.of_forall fun w => (smooth_integrable hg.continuous h w).aestronglyMeasurable)
    (smooth_integrable hg.continuous h v) ?_ ?_
    (kernel_integrable.mul_const (C * ((H+G^2)*(2+bracket v)^2))) ?_
  · exact (kernel_smooth.continuous.measurable.smul
      ((measurable_fderiv ℝ (gradient f)).comp
        (measurable_const.sub (measurable_const.smul measurable_id)))).aestronglyMeasurable
  · filter_upwards with y w hw
    by_cases hy : kernel y = 0
    · simp [hy]
    have hz : ‖w-h • y-v‖ ≤ 2 := by
      rw [mem_ball,dist_eq_norm] at hw
      linarith [norm_sub_le_norm_sub_add_norm_sub (w-h • y) w v,
        shift_le hh w y (kernel_support y (subset_tsupport _ hy))]
    have hz' : w-h • y ∈ closedBall v 2 := by rwa [mem_closedBall,dist_eq_norm]
    have hx : bracket (w-h • y) ≤ 2+bracket v :=
      (bracket_le_dist_add _ _).trans (add_le_add_right hz _)
    rw [norm_smul,Real.norm_of_nonneg (kernel_nonneg y)]
    refine mul_le_mul_of_nonneg_left ((density_hessian hd hp hb _).trans ?_) (kernel_nonneg y)
    have he := (le_abs_self (f (w-h • y))).trans (hC _ hz')
    exact mul_le_mul he (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos _).le hx 2) hA)
      (by positivity) ((hp _).le.trans he)
  · filter_upwards with y w _
    exact ((hg _).hasFDerivAt.comp w
      ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const (h • y))).const_smul (kernel y)

end FengWangKac.Sharp
