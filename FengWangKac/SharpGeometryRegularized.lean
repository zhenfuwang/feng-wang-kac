import FengWangKac.SharpGeometryDerivative

/-!
# Regularized inverse of the affine Gram matrix

The inverse is smooth wherever the shifted lower bound is positive.
For positive regularization this includes every configuration. Its
norm there is bounded by the reciprocal shifted eigenvalue.
-/

noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace FengWangKac.Sharp

variable {N : ℕ} {ε : ℝ} {V : Configuration N}

def regGram (ε : ℝ) (V : Configuration N) : ModeOperator := ε • (1 : ModeOperator) + gram V

def regInv (ε : ℝ) (V : Configuration N) : ModeOperator := Ring.inverse (regGram ε V)

@[simp] theorem regGram_zero (V : Configuration N) : regGram 0 V = gram V := by
  refine ContinuousLinearMap.ext fun q => ?_
  rw [regGram,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,zero_smul,zero_add]

theorem regGram_lower (ε : ℝ) (V : Configuration N) (q : AffineMode) :
    (ε + ell V) * ‖q‖ ≤ ‖regGram ε V q‖ := by
  by_cases hq : q = 0
  · simp [hq]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hq)
  refine le_trans ?_ (real_inner_le_norm q _)
  rw [regGram,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [gram_lower V q]

theorem regGram_unit (h : 0 < ε + ell V) : IsUnit (regGram ε V) := by
  have hi : Function.Injective (regGram ε V) := by
    intro x y hxy
    have hx := regGram_lower ε V (x-y)
    rw [map_sub,hxy,sub_self,norm_zero] at hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hx h) (norm_nonneg _)))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi,(LinearMap.injective_iff_surjective (f := (regGram ε V).toLinearMap)).mp hi⟩

theorem regInv_right (h : 0 < ε + ell V) (q : AffineMode) :
    regGram ε V (regInv ε V q) = q := by
  rw [regInv,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (regGram_unit h),
    ContinuousLinearMap.one_apply]

theorem regInv_left (h : 0 < ε + ell V) (q : AffineMode) :
    regInv ε V (regGram ε V q) = q := by
  rw [regInv,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel _ (regGram_unit h),
    ContinuousLinearMap.one_apply]

theorem norm_regInv (h : 0 < ε + ell V) :
    ‖regInv ε V‖ ≤ (ε + ell V)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [le_inv_mul_iff₀ h]
  exact (regGram_lower ε V (regInv ε V q)).trans_eq (by rw [regInv_right h])

theorem norm_regInv_le (hε : 0 ≤ ε) (he : 0 < ell V) :
    ‖regInv ε V‖ ≤ (ell V)⁻¹ :=
  (norm_regInv (add_pos_of_nonneg_of_pos hε he)).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le he (le_add_of_nonneg_left hε))

theorem contDiff_regGram (ε : ℝ) : ContDiff ℝ 1 (regGram (N := N) ε) :=
  contDiff_const.add contDiff_gram

theorem contDiffAt_regInv (h : 0 < ε + ell V) : ContDiffAt ℝ 1 (regInv ε) V := by
  have hi : ContDiffAt ℝ 1 Ring.inverse (regGram ε V) := by
    obtain ⟨u,hu⟩ := regGram_unit h
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hi.comp V (contDiff_regGram ε).contDiffAt

theorem contDiff_regInv (hε : 0 < ε) : ContDiff ℝ 1 (regInv (N := N) ε) :=
  contDiff_iff_contDiffAt.mpr fun V => contDiffAt_regInv (add_pos_of_pos_of_nonneg hε (ell_nonneg V))

theorem measurable_gram : Measurable (gram (N := N)) := contDiff_gram.continuous.measurable

theorem measurable_regInv (ε : ℝ) : Measurable (regInv (N := N) ε) := by
  classical
  let U : Set ModeOperator := {x | IsUnit x}
  have hc : ContinuousOn Ring.inverse U := by
    intro x hx
    exact (differentiableAt_inverse (𝕜 := ℝ) hx).continuousAt.continuousWithinAt
  have he : (U.piecewise Ring.inverse (fun _ => 0)) = Ring.inverse := by
    funext x
    by_cases h : x ∈ U
    · simp [h]
    · simp [h,Ring.inverse_non_unit x h]
  have hm := hc.measurable_piecewise (continuousOn_const (c := (0 : ModeOperator)))
    Units.isOpen.measurableSet
  rw [he] at hm
  exact hm.comp (contDiff_regGram ε).continuous.measurable

theorem regInv_continuousAt_zero (he : 0 < ell V) :
    ContinuousAt (fun ε => regInv ε V) 0 := by
  have h₀ : 0 < (0:ℝ) + ell V := by simpa using he
  have hc : Continuous (fun ε => regGram ε V) :=
    (continuous_id.smul continuous_const).add continuous_const
  have hi : ContinuousAt Ring.inverse ((fun ε => regGram ε V) 0) :=
    (differentiableAt_inverse (𝕜 := ℝ) (regGram_unit h₀)).continuousAt
  exact hi.comp (f := fun ε => regGram ε V) hc.continuousAt

end FengWangKac.Sharp
