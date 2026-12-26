import FengWangKac.Covariance
import FengWangKac.PairSum
import FengWangKac.Projection

/-!
# Anisotropic coercivity for the Coulomb collision form

Proposition 5.8 of arXiv:2612.05077v1. We use the unordered sum in the
statement and pass to an ordered double sum in the proof. No nondegeneracy
or separation condition on the configuration is necessary.
-/

noncomputable section
open scoped InnerProductSpace
open Finset

namespace FengWangKac

variable {N : ℕ} (V p : Configuration N)

/-- Pair contribution to Γ, with the coefficient acting on a momentum difference. -/
def pairCost (i j : Fin N) : ℝ :=
  ⟪p i - p j, coulomb (V i - V j) (p i - p j)⟫_ℝ

theorem pairCost_comm (i j : Fin N) : pairCost V p i j = pairCost V p j i := by
  rw [pairCost, pairCost, coulomb_quadratic, coulomb_quadratic, ← neg_sub (V i) (V j),
    ← neg_sub (p i) (p j), map_neg, map_neg, LinearMap.neg_apply, neg_neg, norm_neg]

/-- The dissipation form Γ_N of Section 5.2. -/
def collisionForm : ℝ := (∑ i, ∑ j with i < j, pairCost V p i j) / N

theorem collisionForm_ordered :
    collisionForm V p = (∑ i, ∑ j, pairCost V p i j) / (2 * N) := by
  let f (i j : Fin N) := if i < j then pairCost V p i j else 0
  have h (i j : Fin N) : pairCost V p i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, not_lt.mpr h.le]
    · subst j; simp [f, pairCost]
    · simp [f, h, not_lt.mpr h.le, pairCost_comm V p j i]
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  have hd : (∑ i, ∑ j, pairCost V p i j) = 2 * (∑ i, ∑ j, f i j) := by
    simp only [h, sum_add_distrib, hswap, two_mul]
  rw [hd, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [collisionForm, sum_filter, f]

/-- The projection leaves each cross product unchanged. -/
theorem projected_cross (w : Fin N → ℝ) (i j : Fin N) :
    cross (centered w V i - centered w V j) (projected w V p i - projected w V p j) =
    cross (V i - V j) (p i - p j) := by
  have h : projected w V p i - projected w V p j =
      (p i - p j) - projectionSlope w V p • (V i - V j) := by
    rw [projected_apply, projected_apply]; module
  rw [centered_apply, centered_apply, sub_sub_sub_cancel_right, h, map_sub, map_smul,
    cross_self_eq_zero, smul_zero, sub_zero]

/-- The weights are evaluated before centering the velocities. -/
def particleWeights (i : Fin N) : ℝ := weight (V i)

theorem particleWeights_pos (i : Fin N) : 0 < particleWeights V i := weight_pos _

/-- Proposition 5.8. The constant is the sum of the two smallest eigenvalues
of the weighted covariance, with the normalization 1/N built into Q. -/
theorem anisotropic_coercivity (hN : 0 < N) :
    covarianceKappa (particleWeights V) (centered (particleWeights V) V) *
      (∑ i, particleWeights V i * ‖projected (particleWeights V) V p i‖ ^ 2) ≤
    collisionForm V p := by
  let w := particleWeights V
  let x := centered w V
  let y := projected w V p
  have hw : ∀ i, 0 < w i := particleWeights_pos V
  have hc := centered_cross_bound w x y (fun i => (hw i).le)
    (centered_sum_zero hN hw V) (projected_sum_zero hN hw V p)
    (projected_orthogonal_centered hw V p)
  have hpair : (∑ i, ∑ j, w i * w j * ‖cross (x i - x j) (y i - y j)‖ ^ 2) ≤
      ∑ i, ∑ j, pairCost V p i j := by
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    unfold x y
    rw [projected_cross]
    exact weighted_cross_le_coulomb (V i) (V j) (p i - p j)
  rw [collisionForm_ordered]
  calc
    _ ≤ ∑ j, w j * covarianceForm w x (y j) := by
      rw [mul_sum]
      apply sum_le_sum; intro j _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (covarianceForm_lower_bound w x (y j)) (hw j).le
    _ = (2 * ∑ i, ∑ j, w i * w j * ‖cross (x i) (y j)‖ ^ 2) / (2 * N) := by
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), sum_comm (f :=
        fun i j => w i * w j * ‖cross (x i) (y j)‖ ^ 2)]
      simp only [covarianceForm, ← mul_div_assoc, sum_div, mul_sum, mul_assoc, mul_left_comm]
    _ ≤ _ := div_le_div_of_nonneg_right (hc.trans hpair) (by positivity)

end FengWangKac
