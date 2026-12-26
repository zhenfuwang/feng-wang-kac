import FengWangKac.SharpGeometryRayleigh
import FengWangKac.ProjectedDefectObservables
import Mathlib.Analysis.InnerProductSpace.Adjoint
import FengWangKac.SharpDual

/-!
# The four affine modes and the anisotropic metric

Translation and scalar dilation form a four-dimensional Hilbert space.
The adjoint of evaluation is contractive for the dual velocity norm.
-/

noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace FengWangKac.Sharp

abbrev modeCoordinates := WithLp.prodContinuousLinearEquiv 2 ℝ Velocity ℝ

def translation : AffineMode →L[ℝ] Velocity :=
  (ContinuousLinearMap.fst ℝ Velocity ℝ).comp modeCoordinates.toContinuousLinearMap

def dilation : AffineMode →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Velocity ℝ).comp modeCoordinates.toContinuousLinearMap

def linearPart : Velocity →L[ℝ] AffineMode →L[ℝ] Velocity :=
  ContinuousLinearMap.smulRightL ℝ AffineMode Velocity dilation

def affine (v : Velocity) : AffineMode →L[ℝ] Velocity := translation + linearPart v

def pullback (v : Velocity) : Velocity →L[ℝ] AffineMode := ContinuousLinearMap.adjoint (affine v)

theorem affine_apply (v : Velocity) (q : AffineMode) :
    affine v q = q.fst + q.snd • v := rfl

theorem inner_pullback (v z : Velocity) (q : AffineMode) :
    ⟪q,pullback v z⟫_ℝ = ⟪affine v q,z⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem pullback_apply (v z : Velocity) :
    pullback v z = WithLp.toLp 2 (z,⟪v,z⟫_ℝ) := by
  refine ext_inner_left ℝ fun q => ?_
  rw [inner_pullback,affine_apply,inner_add_left,real_inner_smul_left,WithLp.prod_inner_apply]
  simp [RCLike.inner_apply,mul_comm]

theorem affine_le (v : Velocity) (q : AffineMode) : ‖affine v q‖ ≤ bracket v * ‖q‖ := by
  rw [affine_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have hb := bracket_pos v
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,bracket_sq,WithLp.prod_norm_sq_eq_of_L2]
  linarith only [sq_nonneg (‖q.fst‖ * ‖v‖ - ‖q.snd‖)]

theorem norm_affine_le (v : Velocity) : ‖affine v‖ ≤ bracket v :=
  ContinuousLinearMap.opNorm_le_bound _ (bracket_pos _).le (affine_le v)

theorem norm_pullback_le (v : Velocity) : ‖pullback v‖ ≤ bracket v := by
  rw [pullback,LinearIsometryEquiv.norm_map]
  exact norm_affine_le v

theorem pullback_sq (v z : Velocity) : ‖pullback v z‖ ^ 2 = ‖z‖ ^ 2 + ⟪v,z⟫_ℝ ^ 2 := by
  rw [pullback_apply,WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

theorem pullback_dual (v z : Velocity) : ‖pullback v z‖ ^ 2 ≤ dualSq v z := by
  rw [dualSq,← pullback_sq]
  exact le_mul_of_one_le_left (sq_nonneg _) (bracket_ge_one _)

theorem dualSq_le (v z : Velocity) : dualSq v z ≤ bracket v ^ 3 * ‖z‖ ^ 2 := by
  rw [dualSq,← pullback_sq]
  have hs := pow_le_pow_left₀ (norm_nonneg _) (((pullback v).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (norm_pullback_le v) (norm_nonneg _))) 2
  exact (mul_le_mul_of_nonneg_left hs (bracket_pos v).le).trans_eq (by ring)

theorem weighted_affine_dual (v : Velocity) (q : AffineMode) :
    dualSq v (weight v • affine v q) ≤ ‖q‖ ^ 2 := by
  refine (dualSq_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le,mul_pow]
  have hb := bracket_pos v
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (affine_le v q) 2) (sq_nonneg _)) (by positivity)).trans ?_
  rw [weight]
  field_simp
  exact le_mul_of_one_le_left (sq_nonneg _) (bracket_ge_one _)

theorem affine_metric (v : Velocity) (q : AffineMode) :
    metricSq v (affine v q) ≤ 2 * ‖q‖ ^ 2 := by
  unfold metricSq
  have he : cross v (affine v q) = cross v q.fst := by
    rw [affine_apply,map_add,map_smul,cross_self_eq_zero,smul_zero,add_zero]
  rw [he,cross_norm_sq]
  have h : ‖v‖ ^ 2 * ‖q.fst‖ ^ 2 ≤ (bracket v * ‖q‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le Velocity q) 2)
      (sq_nonneg _) (sq_nonneg _)
  have ht := pow_le_pow_left₀ (norm_nonneg _) (affine_le v q) 2
  have hb := bracket_pos v
  rw [weight,inv_mul_le_iff₀ (by positivity)]
  linarith only [h,ht,sq_nonneg ⟪v,q.fst⟫_ℝ,mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (bracket_ge_one v) (by decide : 2 ≤ 3)) (sq_nonneg ‖q‖)]

end FengWangKac.Sharp
