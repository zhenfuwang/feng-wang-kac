import FengWangKac.SharpGeometryProjection
import FengWangKac.SharpGeometryRegularized

/-!
# Matching the affine moments of a test

On a group of N labels, an affine vector q can be realized as the
aggregate affine moments of a field with dual cost of order 1/N.
The regularized version records the exact mismatch as well.
-/

noncomputable section
open Real Finset MeasureTheory
open scoped InnerProductSpace
namespace FengWangKac.Sharp

variable {N : ℕ} {ε : ℝ} {V : Configuration N}

def parallelField (ε : ℝ) (V : Configuration N) (q : AffineMode) (i : Fin N) :=
  (N:ℝ)⁻¹ • weight (V i) • affine (V i) (regInv ε V q)

theorem parallelField_balance (h : 0 < ε + ell V) (q : AffineMode) :
    ε • regInv ε V q + modeSum V (parallelField ε V q) = q := by
  have he := regInv_right h q
  rw [regGram,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,gram_apply,smul_sum] at he
  unfold modeSum parallelField
  simp only [map_smul] at he ⊢
  exact he

theorem parallelField_matches (he : 0 < ell V) (q : AffineMode) :
    modeSum V (parallelField 0 V q) = q := by
  have h := parallelField_balance (ε := 0) (V := V) (by simpa using he) q
  rwa [zero_smul,zero_add] at h

theorem dualSq_smul (a : ℝ) (v z : Velocity) : dualSq v (a • z) = a ^ 2 * dualSq v z := by
  simp only [dualSq,norm_smul,real_inner_smul_right,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem parallelField_dual (h : 0 < ε + ell V) (q : AffineMode) :
    (∑ i, dualSq (V i) (parallelField ε V q i)) ≤
      (N:ℝ)⁻¹ * ((ε + ell V)⁻¹)^2 * ‖q‖ ^ 2 := by
  have hi (i : Fin N) : dualSq (V i) (parallelField ε V q i) ≤
      ((N:ℝ)⁻¹)^2 * (((ε + ell V)⁻¹)^2 * ‖q‖ ^ 2) := by
    rw [parallelField,dualSq_smul,← mul_pow]
    exact mul_le_mul_of_nonneg_left ((weighted_affine_dual _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (((regInv ε V).le_opNorm q).trans
        (mul_le_mul_of_nonneg_right (norm_regInv h) (norm_nonneg _))) 2)) (sq_nonneg _)
  refine (sum_le_sum (s := univ) fun i _ => hi i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hn : N = 0
  · simp [hn]
  field_simp
  exact le_rfl

theorem measurable_regInv_apply (ε : ℝ) :
    Measurable (fun z : Configuration N × AffineMode => regInv ε z.1 z.2) := by
  have hc : Continuous (fun z : ModeOperator × AffineMode => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : Measurable (fun z : Configuration N × AffineMode => (regInv ε z.1,z.2)) :=
    ((measurable_regInv ε).comp measurable_fst).prodMk measurable_snd
  exact hc.measurable.comp hm

theorem continuous_mode (i : Fin N) :
    Continuous (fun z : Configuration N × AffineMode =>
      (N:ℝ)⁻¹ • weight (z.1 i) • affine (z.1 i) z.2) := by
  have hi : Continuous (fun z : Configuration N × AffineMode => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  exact continuous_const.smul ((continuous_weight.comp hi).smul
    ((contDiff_affine.continuous.comp hi).clm_apply continuous_snd))

theorem measurable_parallelField (ε : ℝ) (i : Fin N) :
    Measurable (fun z : Configuration N × AffineMode => parallelField ε z.1 z.2 i) := by
  have hm : Measurable (fun z : Configuration N × AffineMode => (z.1,regInv ε z.1 z.2)) :=
    measurable_fst.prodMk (measurable_regInv_apply ε)
  exact (continuous_mode i).measurable.comp hm

end FengWangKac.Sharp
