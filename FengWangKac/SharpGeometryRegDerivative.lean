import FengWangKac.SharpGeometryRegularized
import FengWangKac.SharpGeometryExpansion

/-!
# Differentiation of the regularized parallel field

A single label changes the Gram matrix by order 1/N. Differentiation
of its inverse costs two factors of the reciprocal spectral bound.
The weighted divergence decomposes into a centered mode and a remainder
with that same single-label cost.
-/

noncomputable section
open Real
open scoped InnerProductSpace
namespace FengWangKac.Sharp

variable {N : ℕ} {ε : ℝ} {V : Configuration N} {i : Fin N} {v : Velocity}

theorem contDiff_regGram_update (ε : ℝ) (V : Configuration N) (i : Fin N) :
    ContDiff ℝ 1 (fun w => regGram ε (Function.update V i w)) := by
  simp_rw [regGram,gram_update]
  exact contDiff_const.add (contDiff_const.smul (contDiff_const.add contDiff_gramAtom))

theorem contDiffAt_regInv_update (h : 0 < ε + ell (Function.update V i v)) :
    ContDiffAt ℝ 1 (fun w => regInv ε (Function.update V i w)) v := by
  have hi : ContDiffAt ℝ 1 Ring.inverse (regGram ε (Function.update V i v)) := by
    obtain ⟨u,hu⟩ := regGram_unit h
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hi.comp v (contDiff_regGram_update ε V i).contDiffAt

private theorem derivative_inverse {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    [NormedAlgebra ℝ R] {x : R} (hx : IsUnit x) (y : R) :
    ‖fderiv ℝ Ring.inverse x y‖ ≤ ‖Ring.inverse x‖ ^ 2 * ‖y‖ := by
  obtain ⟨u,rfl⟩ := hx
  rw [fderiv_inverse,Ring.inverse_unit,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,norm_neg]
  refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _))).trans_eq ?_
  ring

theorem norm_fderiv_regInv_update (h : 0 < ε + ell (Function.update V i v)) :
    ‖fderiv ℝ (fun w => regInv ε (Function.update V i w)) v‖ ≤
      ((ε + ell (Function.update V i v))⁻¹) ^ 2 * (5 / N) := by
  let T := fun w => regGram ε (Function.update V i w)
  have ht : DifferentiableAt ℝ T v := (contDiff_regGram_update ε V i).differentiable le_rfl v
  have hd : ‖fderiv ℝ T v‖ ≤ 5 / N := by
    unfold T regGram
    rw [fderiv_const_add]
    exact norm_fderiv_gram_update V i v
  change ‖fderiv ℝ (Ring.inverse ∘ T) v‖ ≤ _
  have hu : IsUnit (T v) := regGram_unit h
  rw [fderiv_comp v (differentiableAt_inverse (𝕜 := ℝ) hu) ht]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [ContinuousLinearMap.comp_apply,mul_assoc]
  refine (derivative_inverse hu _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (sq_nonneg _))
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_regInv h) 2
  · exact ((fderiv ℝ T v).le_opNorm z).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem norm_fderiv_regInv_apply (h : 0 < ε + ell (Function.update V i v)) (q : AffineMode) :
    ‖fderiv ℝ (fun w => regInv ε (Function.update V i w) q) v‖ ≤
      ((ε + ell (Function.update V i v))⁻¹) ^ 2 * (5 / N) * ‖q‖ := by
  let T := fun w => regInv ε (Function.update V i w)
  let E := ContinuousLinearMap.apply ℝ AffineMode q
  have ht : DifferentiableAt ℝ T v := (contDiffAt_regInv_update h).differentiableAt le_rfl
  change ‖fderiv ℝ (E ∘ T) v‖ ≤ _
  rw [fderiv_comp _ E.differentiableAt ht,ContinuousLinearMap.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖fderiv ℝ T v z q‖ ≤ _
  rw [mul_right_comm _ ‖q‖]
  exact ((fderiv ℝ T v z).le_opNorm q).trans (mul_le_mul_of_nonneg_right
    (((fderiv ℝ T v).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_regInv_update h) (norm_nonneg _))) (norm_nonneg _))

theorem regInv_divergence_error (f : Velocity → ℝ) (V : Configuration N) (i : Fin N)
    (h : 0 < ε + ell V) (q : AffineMode) :
    let A := fun w => regInv ε (Function.update V i w) q
    |velocityDivergence (modeField A) (V i) + ⟪modeField A (V i),logGradient f (V i)⟫_ℝ -
      ⟪weightedDiv f (V i),regInv ε V q⟫_ℝ| ≤
      20 / N * ((ε + ell V)⁻¹)^2 * ‖q‖ := by
  intro A
  have hu : 0 < ε + ell (Function.update V i (V i)) := by rwa [Function.update_eq_self]
  have ha : DifferentiableAt ℝ A (V i) :=
    ((contDiffAt_regInv_update hu).differentiableAt le_rfl).clm_apply (differentiableAt_const _)
  have he : A (V i) = regInv ε V q := by simp [A]
  rw [← he]
  refine (modeField_error f ha).trans ((mul_le_mul_of_nonneg_left
    (norm_fderiv_regInv_apply hu q) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
  rw [Function.update_eq_self]
  ring

end FengWangKac.Sharp
