import FengWangKac.SharpGeometryRegDerivative

/-!
# Aggregate divergence of the parallel field

Only the mean of the centered four-component observable and a remainder
of order 1/N are needed to bound the group divergence.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp

variable {N : ℕ} {V : Configuration N} {ε : ℝ}

def meanWeightedDiv (f : Velocity → ℝ) (V : Configuration N) : AffineMode :=
  (N:ℝ)⁻¹ • ∑ i, weightedDiv f (V i)

def groupDivergence (f : Velocity → ℝ) (ε : ℝ) (V : Configuration N) (q : AffineMode) :=
  (∑ i, let A := fun w => regInv ε (Function.update V i w) q
        velocityDivergence (modeField A) (V i) + ⟪modeField A (V i),logGradient f (V i)⟫_ℝ) / N

theorem groupDivergence_error (f : Velocity → ℝ) (h : 0 < ε + ell V) (q : AffineMode) :
    |groupDivergence f ε V q - ⟪meanWeightedDiv f V,regInv ε V q⟫_ℝ| ≤
      20 / N * ((ε + ell V)⁻¹)^2 * ‖q‖ := by
  let B := 20 / N * ((ε + ell V)⁻¹)^2 * ‖q‖
  have hb : 0 ≤ B := by unfold B; positivity
  rw [groupDivergence,meanWeightedDiv,real_inner_smul_left,sum_inner,← div_eq_inv_mul,
    ← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  have hs := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun i _ => regInv_divergence_error f V i h q)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  refine (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans ?_
  rw [div_eq_inv_mul,← mul_assoc]
  exact mul_le_of_le_one_left hb inv_mul_le_one

theorem groupDivergence_bound (f : Velocity → ℝ) (h : 0 < ε + ell V) (q : AffineMode) :
    |groupDivergence f ε V q| ≤
      (‖meanWeightedDiv f V‖ * (ε + ell V)⁻¹ + 20 / N * ((ε + ell V)⁻¹)^2) * ‖q‖ := by
  have hh := groupDivergence_error f h q
  have hp := (abs_real_inner_le_norm (meanWeightedDiv f V) (regInv ε V q)).trans
    (mul_le_mul_of_nonneg_left (((regInv ε V).le_opNorm q).trans
      (mul_le_mul_of_nonneg_right (norm_regInv h) (norm_nonneg _))) (norm_nonneg _))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1,(abs_le.mp hh).1],
    by linarith only [(abs_le.mp hp).2,(abs_le.mp hh).2]⟩

end FengWangKac.Sharp
