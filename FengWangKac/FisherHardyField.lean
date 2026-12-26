import FengWangKac.LandauMassFlux

/-!
# Regularized radial fields for the Fisher information bound

In dimension three the divergence of the vector field
`(v-y)/(‖v-y‖²+ε)` dominates the regularized inverse square, which in
turn dominates the squared norm of the field. Its bounded derivative
permits global integration by parts against a density with finite Fisher
information.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.FisherHardy

variable {ε : ℝ}

def radius (ε : ℝ) (y v : Velocity) := (‖v-y‖ ^ 2 + ε)⁻¹

def field (ε : ℝ) (y v : Velocity) := radius ε y v • (v-y)

theorem radius_pos (he : 0 < ε) (y v : Velocity) : 0 < radius ε y v := by
  unfold radius
  positivity

theorem radius_le (he : 0 < ε) (y v : Velocity) : radius ε y v ≤ ε⁻¹ :=
  inv_anti₀ he (le_add_of_nonneg_left (sq_nonneg _))

theorem radius_times_sq (he : 0 < ε) (y v : Velocity) :
    radius ε y v ^ 2 * ‖v-y‖ ^ 2 ≤ radius ε y v := by
  have h := radius_pos he y v
  rw [sq,mul_assoc]
  refine mul_le_of_le_one_right h.le ?_
  rw [radius,inv_mul_le_iff₀ (by positivity),mul_one]
  exact le_add_of_nonneg_right he.le

theorem norm_field_sq (he : 0 < ε) (y v : Velocity) :
    ‖field ε y v‖ ^ 2 ≤ radius ε y v := by
  rw [field,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact radius_times_sq he y v

theorem norm_field (he : 0 < ε) (y v : Velocity) :
    ‖field ε y v‖ ≤ 1 + ε⁻¹ := by
  have h := (norm_field_sq he y v).trans (radius_le he y v)
  linarith only [h,sq_nonneg (‖field ε y v‖ - 1/2)]

theorem radius_deriv (he : 0 < ε) (y v : Velocity) :
    HasFDerivAt (radius ε y)
      ((-(2:ℝ) * radius ε y v ^ 2) • innerSL ℝ (v-y)) v := by
  have hs := (hasStrictFDerivAt_norm_sq (v-y)).hasFDerivAt.comp v
    ((hasFDerivAt_id v).sub_const y)
  have hd : HasDerivAt (fun r : ℝ => r⁻¹) (-(1 : ℝ) / (‖v-y‖ ^ 2 + ε) ^ 2)
      (‖v-y‖ ^ 2 + ε) := (hasDerivAt_id' _).inv (by positivity)
  have h := hd.comp_hasFDerivAt v (hs.add_const ε)
  change HasFDerivAt (radius ε y) _ v at h
  convert h using 1
  ext x
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,radius,inv_pow]
  ring

theorem field_diff (he : 0 < ε) (y : Velocity) : Differentiable ℝ (field ε y) := by
  have hr : Differentiable ℝ (radius ε y) := fun v => (radius_deriv he y v).differentiableAt
  exact hr.smul (differentiable_id.sub_const y)

theorem norm_derivative (he : 0 < ε) (y v : Velocity) :
    ‖fderiv ℝ (field ε y) v‖ ≤ 3 * ε⁻¹ := by
  have hr := radius_deriv he y v
  unfold field
  rw [fderiv_fun_smul hr.differentiableAt (differentiableAt_fun_id.sub_const _)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (radius_pos he y v).le,
    ContinuousLinearMap.norm_smulRight_apply,hr.fderiv,norm_smul,
    innerSL_apply_norm,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos zero_lt_two,
    abs_of_nonneg (sq_nonneg _),fderiv_sub_const,fderiv_id',ContinuousLinearMap.norm_id]
  linarith only [radius_times_sq he y v,radius_le he y v]

private theorem divergence_shift (y v : Velocity) :
    velocityDivergence (fun w => w-y) v = 3 := by
  have h (k : Fin 3) : gradient (fun w : Velocity => w k - y k) v k = 1 := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) k
    have he : fderiv ℝ (fun w : Velocity => w k - y k) v = P :=
      (P.hasFDerivAt.sub_const (y k)).fderiv
    have hi := EuclideanSpace.inner_single_right k (1 : ℝ)
      (gradient (fun w : Velocity => w k - y k) v)
    rw [gradient,he] at hi ⊢
    simpa [toDual_symm_apply,P] using hi.symm
  simp [velocityDivergence,h]

theorem divergence_lower (he : 0 < ε) (y v : Velocity) :
    radius ε y v ≤ velocityDivergence (field ε y) v := by
  have hr := radius_deriv he y v
  unfold field
  rw [velocityDivergence_smul hr.differentiableAt (differentiableAt_fun_id.sub_const _),
    divergence_shift,gradient,toDual_symm_apply,hr.fderiv,
    ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,real_inner_self_eq_norm_sq]
  linarith only [radius_times_sq he y v]

end FengWangKac.FisherHardy
