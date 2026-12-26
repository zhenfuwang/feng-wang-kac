import FengWangKac.Coercivity

/-!
# Projected tests for good configurations

Definition 5.9 and the pointwise estimate in Lemma 5.10 of Feng and Wang,
arXiv:2612.05077v1. A test is paired with the input vectors without weights.
Dividing by the particle weights before projecting, and multiplying by them
afterwards, gives the dual projection. The estimate below precedes integration
against the particle law and the treatment of the parallel component.
-/

noncomputable section

open scoped InnerProductSpace
open Finset

namespace FengWangKac

variable {N : ℕ} (V p C : Configuration N)

/-- The empirical test in the defect, with the truncated flux and its mean supplied as
`T` and `J`. The projection identities hold for any family of tests. -/
def defectTest (T : Velocity → Velocity → Velocity) (J : Velocity → Velocity)
    (i : Fin N) : Velocity :=
  (N : ℝ)⁻¹ • (∑ j, T (V i) (V j)) - J (V i)

/-- Diagonal scaling of a test by one scalar per particle. -/
def scaleTest (w : Fin N → ℝ) : Configuration N →ₗ[ℝ] Configuration N where
  toFun x i := w i • x i
  map_add' x y := by funext i; simp only [Pi.add_apply, smul_add]
  map_smul' c x := by funext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_comm (w i) c]

/-- The coefficient of the constant mode in the parallel test. -/
def testShift : Configuration N →ₗ[ℝ] Velocity :=
  (projectionShift (particleWeights V) V).comp (scaleTest (particleWeights V)⁻¹)

/-- The scalar coefficient of the velocity mode in the parallel test. -/
def testSlope : Configuration N →ₗ[ℝ] ℝ :=
  (projectionSlope (particleWeights V) V).comp (scaleTest (particleWeights V)⁻¹)

/-- The perpendicular component of Definition 5.9. -/
def projectedTest : Configuration N →ₗ[ℝ] Configuration N :=
  (scaleTest (particleWeights V)).comp
    ((projected (particleWeights V) V).comp (scaleTest (particleWeights V)⁻¹))

/-- The parallel component of Definition 5.9. -/
def parallelTest : Configuration N →ₗ[ℝ] Configuration N :=
  LinearMap.id - projectedTest V

theorem projectedTest_apply (i : Fin N) :
    projectedTest V C i = C i - parallelTest V C i := by
  change projectedTest V C i = C i - (C i - projectedTest V C i)
  rw [sub_sub_cancel]

theorem parallelTest_apply (i : Fin N) :
    parallelTest V C i = particleWeights V i • (testShift V C + testSlope V C • V i) := by
  let q := scaleTest (particleWeights V)⁻¹ C
  change C i - particleWeights V i • projected (particleWeights V) V q i =
    particleWeights V i •
      (projectionShift (particleWeights V) V q + projectionSlope (particleWeights V) V q • V i)
  have hq : q i = (particleWeights V i)⁻¹ • C i := rfl
  rw [projected_apply, hq, sub_sub, smul_sub, smul_inv_smul₀ (particleWeights_pos V i).ne',
    sub_sub_cancel]

theorem projectedTest_sum_zero (hN : 0 < N) : (∑ i, projectedTest V C i) = 0 :=
  projected_sum_zero hN (particleWeights_pos V) V (scaleTest (particleWeights V)⁻¹ C)

theorem projectedTest_orthogonal (hN : 0 < N) :
    (∑ i, ⟪V i, projectedTest V C i⟫_ℝ) = 0 := by
  change (∑ i, ⟪V i, particleWeights V i •
    projected (particleWeights V) V (scaleTest (particleWeights V)⁻¹ C) i⟫_ℝ) = 0
  simp only [real_inner_smul_right]
  exact projected_orthogonal hN (particleWeights_pos V) V _

theorem projected_parallelTest_orthogonal (hN : 0 < N) :
    (∑ i, ⟪projected (particleWeights V) V p i, parallelTest V C i⟫_ℝ) = 0 := by
  let w := particleWeights V
  have hV : weightedPairing w V (projected w V p) = 0 :=
    projected_orthogonal hN (particleWeights_pos V) V p
  simp only [parallelTest_apply, real_inner_smul_left,
    real_inner_comm _ (projected (particleWeights V) V p _)]
  change weightedPairing w (fun i => testShift V C + testSlope V C • V i) (projected w V p) = 0
  rw [weightedPairing_affine, projected_sum_zero hN (particleWeights_pos V), hV,
    inner_zero_right, mul_zero, zero_add]

/-- The three equivalent pairings in Definition 5.9. -/
theorem projectedTest_pairings (hN : 0 < N) :
    (∑ i, ⟪p i, projectedTest V C i⟫_ℝ) =
      (∑ i, ⟪projected (particleWeights V) V p i, projectedTest V C i⟫_ℝ) ∧
    (∑ i, ⟪projected (particleWeights V) V p i, projectedTest V C i⟫_ℝ) =
      (∑ i, ⟪projected (particleWeights V) V p i, C i⟫_ℝ) := by
  constructor
  · simp only [projected_apply, inner_sub_left, real_inner_smul_left, sum_sub_distrib,
      ← inner_sum, ← mul_sum, projectedTest_sum_zero V C hN, projectedTest_orthogonal V C hN,
      inner_zero_right, mul_zero, sub_zero]
  · simp only [projectedTest_apply, inner_sub_right, sum_sub_distrib,
      projected_parallelTest_orthogonal V p C hN, sub_zero]

private theorem weighted_young {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (x y : Velocity) :
    -⟪x, y⟫_ℝ ≤ a * (w * ‖x‖ ^ 2) + 1 / (4 * a) * (w⁻¹ * ‖y‖ ^ 2) := by
  refine (neg_le_abs _).trans ((abs_real_inner_le_norm x y).trans ?_)
  field_simp
  linarith only [sq_nonneg (2 * a * w * ‖x‖ - ‖y‖)]

/-- Pointwise bound for the perpendicular part of the defect in Lemma 5.10.
The lower bound on the covariance eigenvalue sum is the good configuration
hypothesis used in this step. -/
theorem projectedTest_bound (hN : 0 < N) {ε c₀ : ℝ} (hε : 0 < ε) (hc : 0 < c₀)
    (hk : c₀ ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V)) :
    -(∑ i, ⟪p i, projectedTest V C i⟫_ℝ) ≤ ε * collisionForm V p +
      1 / (4 * ε * c₀) * ∑ i, (particleWeights V i)⁻¹ * ‖C i‖ ^ 2 := by
  obtain ⟨h₁, h₂⟩ := projectedTest_pairings V p C hN
  rw [h₁, h₂, ← sum_neg_distrib]
  have hs := sum_le_sum (s := univ) fun i _ =>
    weighted_young (mul_pos hε hc) (particleWeights_pos V i)
      (projected (particleWeights V) V p i) (C i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_assoc (4 : ℝ) ε c₀,
    mul_assoc ε c₀] at hs
  refine hs.trans (add_le_add_right ?_ _)
  apply mul_le_mul_of_nonneg_left _ hε.le
  refine (mul_le_mul_of_nonneg_right hk ?_).trans (anisotropic_coercivity V p hN)
  exact sum_nonneg fun i _ => mul_nonneg (particleWeights_pos V i).le (sq_nonneg _)

end FengWangKac
