import FengWangKac.SharpGeometryGram

/-!
# Dependence of the Gram matrix on a single label

The derivative of each weighted Gram summand has a uniform bound.
Normalization by the sample size gives the corresponding bound on
each partial derivative of the empirical Gram matrix.
-/

noncomputable section
open Real Finset
namespace FengWangKac.Sharp
variable {N : ℕ}

theorem norm_linearPart : ‖linearPart‖ ≤ 1 := by
  have h : ‖dilation‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
    rw [one_mul]
    exact WithLp.norm_snd_le Velocity q
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖dilation.smulRight v‖ ≤ _
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem contDiff_affine : ContDiff ℝ 1 affine := contDiff_const.add linearPart.contDiff

theorem norm_fderiv_affine (v : Velocity) : ‖fderiv ℝ affine v‖ ≤ 1 := by
  unfold affine
  rw [fderiv_const_add,ContinuousLinearMap.fderiv]
  exact norm_linearPart

private def adjL : (AffineMode →L[ℝ] Velocity) →L[ℝ] (Velocity →L[ℝ] AffineMode) :=
  (ContinuousLinearMap.adjoint : (AffineMode →L[ℝ] Velocity) ≃ₗᵢ[ℝ]
    (Velocity →L[ℝ] AffineMode)).toContinuousLinearEquiv.toContinuousLinearMap

theorem contDiff_pullback : ContDiff ℝ 1 pullback := adjL.contDiff.comp contDiff_affine

theorem norm_fderiv_pullback (v : Velocity) : ‖fderiv ℝ pullback v‖ ≤ 1 := by
  change ‖fderiv ℝ (adjL ∘ affine) v‖ ≤ 1
  rw [fderiv_comp _ adjL.differentiableAt (contDiff_affine.differentiable le_rfl _),
    ContinuousLinearMap.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  change ‖ContinuousLinearMap.adjoint (fderiv ℝ affine v z)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((fderiv ℝ affine v).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_affine v) (norm_nonneg _))

theorem contDiff_gramAtom : ContDiff ℝ 1 gramAtom :=
  contDiff_weight.smul (contDiff_pullback.clm_comp contDiff_affine)

theorem contDiff_gram : ContDiff ℝ 1 (gram : Configuration N → ModeOperator) :=
  contDiff_const.smul (ContDiff.sum fun i _ => contDiff_gramAtom.comp (contDiff_apply ℝ Velocity i))

private theorem norm_fderiv_product (v : Velocity) :
    ‖fderiv ℝ (fun w => (pullback w).comp (affine w)) v‖ ≤ 2 * bracket v := by
  rw [fderiv_clm_comp (contDiff_pullback.differentiable le_rfl v)
    (contDiff_affine.differentiable le_rfl v)]
  have hb := bracket_pos v
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖(pullback v).comp (fderiv ℝ affine v z) +
    (fderiv ℝ pullback v z).comp (affine v)‖ ≤ _
  have ha : ‖fderiv ℝ affine v z‖ ≤ ‖z‖ :=
    ((fderiv ℝ affine v).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_fderiv_affine v))
  have hp : ‖fderiv ℝ pullback v z‖ ≤ ‖z‖ :=
    ((fderiv ℝ pullback v).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_fderiv_pullback v))
  refine ((norm_add_le _ _).trans (add_le_add
    (((pullback v).opNorm_comp_le _).trans
      (mul_le_mul (norm_pullback_le v) ha (norm_nonneg _) hb.le))
    (((fderiv ℝ pullback v z).opNorm_comp_le _).trans
      (mul_le_mul hp (norm_affine_le v) (norm_nonneg _) (norm_nonneg _))))).trans_eq ?_
  ring

theorem norm_fderiv_gramAtom (v : Velocity) : ‖fderiv ℝ gramAtom v‖ ≤ 5 := by
  unfold gramAtom
  rw [fderiv_fun_smul (contDiff_weight.differentiable le_rfl v)
    ((contDiff_pullback.clm_comp contDiff_affine).differentiable le_rfl v)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  let D := fderiv ℝ (fun w => (pullback w).comp (affine w)) v
  change ‖weight v • D z + fderiv ℝ weight v z • (pullback v).comp (affine v)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le,norm_smul]
  have hb := bracket_pos v
  have hx := bracket_ge_one v
  have hs : ‖(pullback v).comp (affine v)‖ ≤ bracket v ^ 2 := by
    rw [sq]
    exact ((pullback v).opNorm_comp_le _).trans
      (mul_le_mul (norm_pullback_le v) (norm_affine_le v) (norm_nonneg _) hb.le)
  have hd := (D.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_product v) (norm_nonneg _))
  have hw := ((fderiv ℝ weight v).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_weight v) (norm_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left hd (weight_pos v).le)
    (mul_le_mul hw hs (norm_nonneg _) (by positivity))).trans ?_
  have hl : weight v * (2 * bracket v) + 3 / bracket v ^ 4 * bracket v ^ 2 ≤ 5 := by
    rw [weight]
    field_simp
    linarith [one_le_pow₀ (n := 2) hx]
  linarith only [mul_le_mul_of_nonneg_right hl (norm_nonneg z)]

theorem gram_update (V : Configuration N) (i : Fin N) (v : Velocity) :
    gram (Function.update V i v) =
      (N:ℝ)⁻¹ • ((∑ j ∈ univ.erase i, gramAtom (V j)) + gramAtom v) := by
  rw [gram,← sum_erase_add _ _ (mem_univ i),Function.update_self]
  congr 2
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem norm_fderiv_gram_update (V : Configuration N) (i : Fin N) (v : Velocity) :
    ‖fderiv ℝ (fun w => gram (Function.update V i w)) v‖ ≤ 5 / N := by
  simp_rw [gram_update]
  have hd : DifferentiableAt ℝ
      (fun w => (∑ j ∈ univ.erase i, gramAtom (V j)) + gramAtom w) v :=
    (differentiableAt_const _).add (contDiff_gramAtom.differentiable le_rfl v)
  rw [fderiv_fun_const_smul hd,fderiv_const_add,div_eq_inv_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ gramAtom v).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_gramAtom v) (norm_nonneg _))) (by positivity)

end FengWangKac.Sharp
