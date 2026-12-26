import FengWangKac.SharpGeometryDivergence
import FengWangKac.FluxCutoff

/-!
# Divergence of a field with variable affine coefficients

Differentiating the mode coefficients contributes a controlled error.
The remaining term pairs the coefficients with the centered vector.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp

variable {A : Velocity → AffineMode} {v : Velocity}

def modeField (A : Velocity → AffineMode) (v : Velocity) := weight v • affine v (A v)

theorem modeField_eq (A : Velocity → AffineMode) (v : Velocity) :
    modeField A v = weight v • translation (A v) + dilation (A v) • weight v • v := by
  rw [modeField,affine_apply,smul_add,smul_comm (weight v) (A v).snd]
  rfl

private theorem sum_div {X Y : Velocity → Velocity}
    (hX : DifferentiableAt ℝ X v) (hY : DifferentiableAt ℝ Y v) :
    velocityDivergence (fun w => X w + Y w) v =
      velocityDivergence X v + velocityDivergence Y v := by
  rw [velocityDivergence,velocityDivergence,velocityDivergence,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hx : DifferentiableAt ℝ (fun w => X w k) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hX
  have hy : DifferentiableAt ℝ (fun w => Y w k) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hY
  simp only [PiLp.add_apply,gradient,fderiv_fun_add hx hy,map_add]

theorem modeField_divergence (f : Velocity → ℝ) (ha : DifferentiableAt ℝ A v) :
    velocityDivergence (modeField A) v + ⟪modeField A v,logGradient f v⟫_ℝ =
      ⟪weightedDiv f v,A v⟫_ℝ + weight v *
        (velocityDivergence (translation ∘ A) v + ⟪gradient (dilation ∘ A) v,v⟫_ℝ) := by
  have hw := contDiff_weight.differentiable le_rfl v
  have hy : DifferentiableAt ℝ (fun w : Velocity => weight w • w) v := hw.smul differentiableAt_fun_id
  have ht := translation.differentiableAt.comp v ha
  have hd := dilation.differentiableAt.comp v ha
  have h₁ : DifferentiableAt ℝ (fun w : Velocity => weight w • (translation ∘ A) w) v :=
    hw.smul ht
  have h₂ : DifferentiableAt ℝ (fun w : Velocity => (dilation ∘ A) w • weight w • w) v :=
    hd.smul hy
  have he : modeField A = fun w =>
      weight w • (translation ∘ A) w + (dilation ∘ A) w • weight w • w :=
    funext (modeField_eq A)
  rw [he,sum_div h₁ h₂,velocityDivergence_smul hw ht,velocityDivergence_smul hd hy,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,weightedDiv_inner,weightScore,radialWeightScore,
    inner_add_left,real_inner_smul_left,real_inner_comm (logGradient f v)]
  change _ = ⟪gradient weight v,(translation ∘ A) v⟫_ℝ + weight v *
    ⟪logGradient f v,(translation ∘ A) v⟫_ℝ +
    (velocityDivergence (fun w : Velocity => weight w • w) v +
      weight v * ⟪v,logGradient f v⟫_ℝ) * (dilation ∘ A) v + _
  ring

theorem modeField_error (f : Velocity → ℝ) (ha : DifferentiableAt ℝ A v) :
    |velocityDivergence (modeField A) v + ⟪modeField A v,logGradient f v⟫_ℝ -
      ⟪weightedDiv f v,A v⟫_ℝ| ≤ 4 * ‖fderiv ℝ A v‖ := by
  rw [modeField_divergence f ha,add_sub_cancel_left,abs_mul,abs_of_pos (weight_pos _)]
  have ht : ‖fderiv ℝ (translation ∘ A) v‖ ≤ ‖fderiv ℝ A v‖ := by
    rw [fderiv_comp _ translation.differentiableAt ha,ContinuousLinearMap.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    exact (WithLp.norm_fst_le Velocity _).trans ((fderiv ℝ A v).le_opNorm x)
  have hd : ‖gradient (dilation ∘ A) v‖ ≤ ‖fderiv ℝ A v‖ := by
    rw [gradient,LinearIsometryEquiv.norm_map,fderiv_comp _ dilation.differentiableAt ha,
      ContinuousLinearMap.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    exact (WithLp.norm_snd_le Velocity _).trans ((fderiv ℝ A v).le_opNorm x)
  have hd₁ := (velocityDivergence_le (translation.differentiableAt.comp v ha)).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hd₂ := (abs_real_inner_le_norm (gradient (dilation ∘ A) v) v).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hd₁ hd₂))
    (weight_pos _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (weight_moments v).1 (norm_nonneg (fderiv ℝ A v)),
    mul_le_mul_of_nonneg_right (weight_moments v).2.1 (norm_nonneg (fderiv ℝ A v))]

end FengWangKac.Sharp
