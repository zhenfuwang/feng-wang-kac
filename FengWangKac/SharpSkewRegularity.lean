import FengWangKac.SharpSkewDual
import FengWangKac.LandauEntropyPair

/-!
# Regularity of the matrix fields in the radial cancellation

The first derivatives in both velocities have at most polynomial
growth. The skew matrix itself is linear in the second velocity.
-/

noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace FengWangKac.Sharp.Skew

abbrev Operator := Velocity →L[ℝ] Velocity

private def rankOne : Velocity →L[ℝ] Velocity →L[ℝ] Operator :=
  (ContinuousLinearMap.smulRightL ℝ Velocity Velocity).comp (innerSL ℝ)

private def wedge : Velocity →L[ℝ] Velocity →L[ℝ] Operator := rankOne.flip - rankOne

private theorem norm_wedge (v w : Velocity) : ‖wedge v w‖ ≤ 2 * ‖v‖ * ‖w‖ := by
  change ‖(innerSL ℝ w).smulRight v - (innerSL ℝ v).smulRight w‖ ≤ _
  refine (norm_sub_le _ _).trans_eq ?_
  rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm,innerSL_apply_norm]
  ring

theorem K_smooth : ContDiff ℝ 1 (fun z : Velocity × Velocity => K z.1 z.2) :=
  (contDiff_weight.comp contDiff_fst).smul
    ((wedge.contDiff.comp contDiff_fst).clm_apply contDiff_snd)

theorem K_derivative_left (v w : Velocity) :
    bracket v ^ 3 * ‖fderiv ℝ (fun u => K u w) v‖ ≤ 8 * bracket w := by
  have he : (fun u => K u w) = fun u => weight u • wedge.flip w u := rfl
  have hb := bracket_pos v
  rw [he,fderiv_fun_smul (contDiff_weight.differentiable le_rfl v)
    (wedge.flip w).differentiableAt,ContinuousLinearMap.fderiv]
  have hw : ‖wedge.flip w‖ ≤ 2 * bracket w := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (bracket_pos _).le)
      fun z => ?_
    exact (norm_wedge z w).trans (by linarith only [mul_le_mul_of_nonneg_left (norm_le_bracket w) (norm_nonneg z)])
  have hu : ‖wedge.flip w v‖ ≤ 2 * bracket w * bracket v :=
    ((wedge.flip w).le_opNorm v).trans
      (mul_le_mul hw (norm_le_bracket v) (norm_nonneg _) (mul_nonneg zero_le_two (bracket_pos _).le))
  refine (mul_le_mul_of_nonneg_left (norm_add_le (weight v • wedge.flip w)
    ((fderiv ℝ weight v).smulRight (wedge.flip w v))) (by positivity : 0 ≤ bracket v ^ 3)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le,ContinuousLinearMap.norm_smulRight_apply]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw (weight_pos _).le)
    (mul_le_mul (norm_fderiv_weight v) hu (norm_nonneg _) (by positivity)))
    (by positivity : 0 ≤ bracket v ^ 3)).trans_eq ?_
  rw [weight]
  field_simp
  ring

def K_linear (v : Velocity) : Velocity →L[ℝ] Operator := weight v • wedge v

theorem K_linear_apply (v w : Velocity) : K_linear v w = K v w := rfl

theorem K_derivative_right (v w : Velocity) :
    bracket v ^ 2 * ‖fderiv ℝ (K v) w‖ ≤ 2 := by
  have he : K v = ⇑(K_linear v) := rfl
  rw [he,ContinuousLinearMap.fderiv]
  have hb := bracket_pos v
  rw [← le_div_iff₀' (by positivity)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖weight v • wedge v z‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (weight_pos v).le]
  refine (mul_le_mul_of_nonneg_left (norm_wedge v z) (weight_pos _).le).trans ?_
  rw [weight]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg z)]

theorem divK_continuous : Continuous (fun z : Velocity × Velocity => divK z.1 z.2) := by
  have hg : Continuous (gradient weight) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp
      (contDiff_weight.continuous_fderiv le_rfl)
  have hw := continuous_weight
  unfold divK
  fun_prop

theorem A0_continuous : Continuous A0 := by
  have continuous_bracket : Continuous bracket := by unfold bracket; fun_prop
  unfold A0
  exact ((continuous_bracket.inv₀ (fun x => (bracket_pos x).ne')).smul continuous_const).sub
    (continuous_weight.smul (rankOne.continuous.clm_apply continuous_id))

theorem B_measurable {f : Velocity → ℝ} {G H : ℝ} (h : FluxBounds f G H) :
    Measurable (fun z : Velocity × Velocity => B f z.1 z.2) :=
  (h.measurable_collisionFlux_pair.sub
    ((A0_continuous.comp continuous_fst).clm_apply
      (h.diff.continuous.comp continuous_fst)).measurable).sub
    (K_smooth.continuous.clm_apply (h.diff.continuous.comp continuous_fst)).measurable

end FengWangKac.Sharp.Skew
