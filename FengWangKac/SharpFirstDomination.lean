import FengWangKac.SharpFirstMajor
import FengWangKac.SharpFirstAdditive

/-! # Controlling a compact particle flux with fourth moments -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.First

variable {n : ℕ}

private theorem coulomb_abs (z p q : Velocity) :
    |⟪p,coulomb z q⟫_ℝ| ≤ ⟪p,coulomb z p⟫_ℝ +
      ‖z‖⁻¹^2 + ‖q‖^4 := by
  have hu := coulomb_young zero_lt_one z p q
  have hv := coulomb_young zero_lt_one z (-p) q
  have he : coulomb z (-p) = -coulomb z p := by
    simp only [coulomb,inner_neg_right,neg_div,neg_smul]
    module
  rw [he,inner_neg_left,inner_neg_left,inner_neg_right] at hv
  have hb : ⟪coulomb z q,q⟫_ℝ ≤ ‖z‖⁻¹ * ‖q‖^2 := by
    refine (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_coulomb_le z q) (norm_nonneg _)).trans_eq ?_)
    ring
  have hc : ‖z‖⁻¹ * ‖q‖^2 ≤ ‖z‖⁻¹^2 + ‖q‖^4 := by
    nlinarith only [sq_nonneg (‖z‖⁻¹ - ‖q‖^2),sq_nonneg ‖z‖⁻¹,sq_nonneg (‖q‖^2)]
  rw [abs_le]
  constructor <;> linarith only [hu,hv,hb,hc,sq_nonneg ‖z‖⁻¹,sq_nonneg (‖q‖^2)]

def pairMajor (W : Velocity → ℝ) (v w : Velocity) :=
  ‖v-w‖⁻¹^2 + 8 * (W v + W w)

def particleMajor (W : Velocity → ℝ) (V : Configuration n) :=
  (∑ i, ∑ j ∈ Ioi i, pairMajor W (V i) (V j)) / n

theorem frozen_bound {q W : Velocity → ℝ} (h : ∀ v, ‖gradient q v‖^4 ≤ W v)
    (V p : Configuration n) :
    |frozenPairing (weight q) V p| ≤ collisionForm V p + particleMajor W V := by
  simp only [frozenPairing,collisionForm,particleMajor,abs_div,Nat.abs_cast,
    ← add_div,filter_lt_eq_Ioi,← sum_add_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [pairCost,collisionFlux,weight_gradient,pairMajor,← add_assoc]
  refine (coulomb_abs _ _ _).trans (add_le_add le_rfl ?_)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4).trans
    ((add_fourth _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (h _) (h _)) (by norm_num)))

end FengWangKac.Sharp.First
