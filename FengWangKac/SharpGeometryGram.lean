import FengWangKac.SharpGeometryAffine

/-!
# Gram matrix of translation and dilation

The three coordinates of an affine mode are scalar affine functions of
velocity. Their squared coefficients sum to at least the squared norm
of the mode. Thus the least scalar Rayleigh quotient controls the
Gram matrix of the four conserved directions.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp
open Geometry

variable {N : ℕ}

abbrev ModeOperator := AffineMode →L[ℝ] AffineMode

def gramAtom (v : Velocity) : ModeOperator :=
  weight v • (pullback v).comp (affine v)

def gram (V : Configuration N) : ModeOperator :=
  (N:ℝ)⁻¹ • ∑ i, gramAtom (V i)

theorem gram_apply (V : Configuration N) (q : AffineMode) :
    gram V q = (N:ℝ)⁻¹ • ∑ i, pullback (V i) (weight (V i) • affine (V i) q) := by
  simp only [gram,gramAtom,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,map_smul]

theorem gram_inner (V : Configuration N) (q r : AffineMode) :
    ⟪q,gram V r⟫_ℝ = (∑ i, weight (V i) * ⟪affine (V i) q,affine (V i) r⟫_ℝ) / N := by
  simp only [gram_apply,real_inner_smul_right,inner_sum,inner_pullback,div_eq_inv_mul]

theorem gram_symmetric (V : Configuration N) (q r : AffineMode) :
    ⟪q,gram V r⟫_ℝ = ⟪gram V q,r⟫_ℝ := by
  rw [real_inner_comm r,gram_inner,gram_inner]
  simp_rw [real_inner_comm (affine _ r) (affine _ q)]

theorem norm_gramAtom (v : Velocity) : ‖gramAtom v‖ ≤ 1 := by
  rw [gramAtom,norm_smul,Real.norm_of_nonneg (weight_pos v).le]
  have hb := bracket_pos v
  refine (mul_le_mul_of_nonneg_left (((pullback v).opNorm_comp_le (affine v)).trans
    (mul_le_mul (norm_pullback_le v) (norm_affine_le v) (norm_nonneg _) hb.le))
    (weight_pos v).le).trans ?_
  rw [weight,inv_mul_le_iff₀ (by positivity),mul_one,← sq]
  exact pow_le_pow_right₀ (bracket_ge_one v) (by decide)

theorem norm_gram (V : Configuration N) : ‖gram V‖ ≤ 1 := by
  rw [gram,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h : ‖∑ i, gramAtom (V i)‖ ≤ (N:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => norm_gramAtom (V i))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans
    (inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _))

theorem gram_lower (V : Configuration N) (q : AffineMode) :
    ell V * ‖q‖ ^ 2 ≤ ⟪q,gram V q⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let u := fun j => (WithLp.toLp 2 (q.snd • e j,⟪q.fst,e j⟫_ℝ) : AffineMode)
  have hu : ‖q‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 := by
    simp only [u,WithLp.prod_norm_sq_eq_of_L2,WithLp.toLp_fst,WithLp.toLp_snd,
      norm_smul,e.orthonormal.1,mul_one,Real.norm_eq_abs,sq_abs,sum_add_distrib,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,e.sum_sq_inner_left]
    norm_num
    linarith [sq_nonneg q.snd]
  have he (v : Velocity) (j : Fin 3) : ⟪frame v,u j⟫_ℝ = ⟪affine v q,e j⟫_ℝ := by
    simp only [frame_inner,u,WithLp.toLp_fst,WithLp.toLp_snd,affine_apply,inner_add_left,
      real_inner_smul_left,real_inner_smul_right,add_comm]
  refine ((mul_le_mul_of_nonneg_left hu (ell_nonneg V)).trans ?_)
  rw [mul_sum]
  refine (sum_le_sum (fun j _ => ell_rayleigh V (u j))).trans_eq ?_
  simp only [gram_inner,empirical,observation,he,real_inner_self_eq_norm_sq]
  rw [← sum_div,sum_comm]
  simp_rw [← mul_sum,e.sum_sq_inner_left]

end FengWangKac.Sharp
