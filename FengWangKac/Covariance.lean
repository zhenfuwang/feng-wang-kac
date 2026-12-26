import FengWangKac.Kernel
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The covariance bound in Proposition 5.8

The input velocities are the centered vectors of Section 5.2. The weighted
second moment operator Q is symmetric. The cross-product form represents
(tr Q) I − Q, so its smallest eigenvalue is the sum of the two smallest
eigenvalues of Q. We use the real spectral theorem with multiplicities.
-/

noncomputable section

open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} (w : Fin N → ℝ) (V : Configuration N)

/-- The weighted cross-product form of the centered velocities. -/
def covarianceForm (w : Fin N → ℝ) (V : Configuration N) (u : Velocity) : ℝ :=
  (∑ i, w i * ‖cross (V i) u‖ ^ 2) / N

/-- The weighted covariance Q, normalized by the particle count. -/
def covarianceOperator : Velocity →ₗ[ℝ] Velocity :=
  (N : ℝ)⁻¹ • ∑ i, w i • (innerₗ Velocity (V i)).smulRight (V i)

theorem covariance_inner (u z : Velocity) :
    ⟪covarianceOperator w V u, z⟫_ℝ =
      (∑ i, w i * (⟪V i, u⟫_ℝ * ⟪V i, z⟫_ℝ)) / N := by
  simp only [covarianceOperator, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, innerₗ_apply, real_inner_smul_left, sum_inner, div_eq_inv_mul]

theorem covariance_symmetric : (covarianceOperator w V).IsSymmetric := by
  intro u z
  rw [real_inner_comm (covarianceOperator w V z) u, covariance_inner, covariance_inner]
  simp_rw [mul_comm ⟪_, u⟫_ℝ ⟪_, z⟫_ℝ]

theorem covariance_quadratic (u : Velocity) :
    ⟪covarianceOperator w V u, u⟫_ℝ = (∑ i, w i * ⟪V i, u⟫_ℝ ^ 2) / N := by
  simp only [covariance_inner, sq]

theorem covariance_nonneg (hw : ∀ i, 0 ≤ w i) (u : Velocity) :
    0 ≤ ⟪covarianceOperator w V u, u⟫_ℝ := by
  rw [covariance_quadratic]
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (Nat.cast_nonneg _)

/-- The covariance eigenvalues in decreasing order. -/
def covarianceEigenvalues : Fin 3 → ℝ :=
  (covariance_symmetric w V).eigenvalues finrank_euclideanSpace_fin

def covarianceEigenbasis : OrthonormalBasis (Fin 3) ℝ Velocity :=
  (covariance_symmetric w V).eigenvectorBasis finrank_euclideanSpace_fin

theorem covariance_eigenvalues_antitone : Antitone (covarianceEigenvalues w V) :=
  (covariance_symmetric w V).eigenvalues_antitone finrank_euclideanSpace_fin

theorem covariance_apply_eigenbasis (j : Fin 3) :
    covarianceOperator w V (covarianceEigenbasis w V j) =
      covarianceEigenvalues w V j • covarianceEigenbasis w V j :=
  (covariance_symmetric w V).apply_eigenvectorBasis finrank_euclideanSpace_fin j

theorem covariance_eigenvalue_eq (j : Fin 3) :
    covarianceEigenvalues w V j =
      (∑ i, w i * ⟪V i, covarianceEigenbasis w V j⟫_ℝ ^ 2) / N := by
  rw [← covariance_quadratic, covariance_apply_eigenbasis, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (covarianceEigenbasis w V).orthonormal.1 j, one_pow, mul_one]

theorem covariance_eigenvalue_nonneg (hw : ∀ i, 0 ≤ w i) (j : Fin 3) :
    0 ≤ covarianceEigenvalues w V j := by
  rw [covariance_eigenvalue_eq, ← covariance_quadratic]
  exact covariance_nonneg w V hw _

theorem sum_covariance_eigenvalues :
    ∑ j, covarianceEigenvalues w V j = (∑ i, w i * ‖V i‖ ^ 2) / N := by
  simp_rw [covariance_eigenvalue_eq]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (covarianceEigenbasis w V).sum_sq_inner_left]

/-- Rayleigh bound in the orthonormal eigenbasis. -/
theorem covariance_quadratic_le (u : Velocity) :
    ⟪covarianceOperator w V u, u⟫_ℝ ≤ covarianceEigenvalues w V 0 * ‖u‖ ^ 2 := by
  let e := covarianceEigenbasis w V
  rw [← e.sum_inner_mul_inner _ _, ← e.sum_sq_inner_right u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [covariance_symmetric w V u (e i)]
  unfold e
  rw [covariance_apply_eigenbasis, real_inner_smul_right,
    real_inner_comm (covarianceEigenbasis w V i) u, mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (covariance_eigenvalues_antitone w V (Fin.zero_le i))
    (sq_nonneg _)

/-- The cross-product quadratic form is the trace term minus the covariance term. -/
theorem covarianceForm_eq (u : Velocity) :
    covarianceForm w V u =
      (∑ j, covarianceEigenvalues w V j) * ‖u‖ ^ 2 - ⟪covarianceOperator w V u, u⟫_ℝ := by
  rw [covarianceForm, covariance_quadratic, sum_covariance_eigenvalues]
  simp_rw [cross_norm_sq, mul_sub, ← mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div]
  ring

/-- The sum of the two smallest eigenvalues of Q. -/
def covarianceKappa : ℝ := covarianceEigenvalues w V 1 + covarianceEigenvalues w V 2

theorem covarianceKappa_nonneg (hw : ∀ i, 0 ≤ w i) :
    0 ≤ covarianceKappa w V :=
  add_nonneg (covariance_eigenvalue_nonneg w V hw 1) (covariance_eigenvalue_nonneg w V hw 2)

/-- The lower bound used for each projected vector in Proposition 5.8. -/
theorem covarianceForm_lower_bound (u : Velocity) :
    covarianceKappa w V * ‖u‖ ^ 2 ≤ covarianceForm w V u := by
  rw [covarianceForm_eq, Fin.sum_univ_three, covarianceKappa]
  linarith only [covariance_quadratic_le w V u]

/-- Equality holds along a unit eigenvector for the largest eigenvalue of Q. -/
theorem covarianceForm_at_top_eigenvector :
    covarianceForm w V (covarianceEigenbasis w V 0) = covarianceKappa w V := by
  rw [covarianceForm_eq, covariance_apply_eigenbasis, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (covarianceEigenbasis w V).orthonormal.1 0,
    Fin.sum_univ_three, covarianceKappa]
  ring

/-- Variational characterization, including configurations with repeated eigenvalues. -/
theorem covarianceForm_lower_bound_iff (κ : ℝ) :
    (∀ u, κ * ‖u‖ ^ 2 ≤ covarianceForm w V u) ↔ κ ≤ covarianceKappa w V := by
  constructor
  · intro h
    have htop := h (covarianceEigenbasis w V 0)
    rwa [covarianceForm_at_top_eigenvector, (covarianceEigenbasis w V).orthonormal.1 0,
      one_pow, mul_one] at htop
  · intro h u
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (covarianceForm_lower_bound w V u)

end FengWangKac
