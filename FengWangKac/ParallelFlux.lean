import FengWangKac.LargeNumbers
import FengWangKac.MacroscopicCoercivity

/-!
# Cancellation of the singular interaction in the parallel test

The affine modes of the truncated pair field vanish by antisymmetry
and tangency. The projection coefficients of Definition 5.9 thus involve
only the regular averaged field. We keep the sums unnormalized so the
denominator of the slope is exactly N times the covariance trace.
-/

noncomputable section
open Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

def weightTotal (V : Configuration N) := ∑ i, particleWeights V i

def velocityCenter (V : Configuration N) := weightedMean (particleWeights V) V

def weightedSpread (V : Configuration N) :=
  ∑ i, particleWeights V i * ‖V i - velocityCenter V‖ ^ 2

theorem weightTotal_pos (hN : 0 < N) (V : Configuration N) : 0 < weightTotal V :=
  sum_pos (fun i _ => particleWeights_pos V i) ⟨⟨0,hN⟩, mem_univ _⟩

theorem weightedSpread_nonneg (V : Configuration N) : 0 ≤ weightedSpread V :=
  sum_nonneg fun i _ => mul_nonneg (particleWeights_pos V i).le (sq_nonneg _)

theorem weightedSpread_covariance (V : Configuration N) :
    weightedSpread V / N =
      ∑ i, covarianceEigenvalues (particleWeights V) (centered (particleWeights V) V) i :=
  (sum_covariance_eigenvalues _ _).symm

theorem weightedSpread_lower (hN : 0 < N) {c : ℝ} {V : Configuration N}
    (hk : c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V)) :
    c * N ≤ weightedSpread V := by
  rw [← le_div_iff₀ (by positivity : 0 < (N : ℝ)), weightedSpread_covariance, Fin.sum_univ_three]
  have h := covariance_eigenvalue_nonneg (particleWeights V) (centered (particleWeights V) V)
    (fun i => (particleWeights_pos V i).le) 0
  unfold covarianceKappa at hk
  linarith

theorem smallFlux_swap (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :
    smallFlux f R w v = -smallFlux f R v w := by
  rw [smallFlux, smallFlux, collisionFlux_swap f v w, mul_comm, smul_neg]

theorem smallFlux_radial (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :
    ⟪v, smallFlux f R v w⟫_ℝ = ⟪w, smallFlux f R v w⟫_ℝ := by
  rw [smallFlux, real_inner_smul_right, collisionFlux_radial, real_inner_smul_right]

private theorem sum_skew_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin N → Fin N → E) (h : ∀ i j, A i j = -A j i) : ∑ i, ∑ j, A i j = 0 := by
  have he : (∑ i, ∑ j, A i j) = -(∑ i, ∑ j, A i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h j i
  have ha : (2 : ℝ) • (∑ i, ∑ j, A i j) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr he
  exact (smul_eq_zero.mp ha).resolve_left (by norm_num)

variable (f : Velocity → ℝ) (R : ℝ) (V : Configuration N)

theorem sum_smallFluxTest :
    (∑ i, smallFluxTest f R V i) = -(∑ i, smallMeanFlux f R (V i)) := by
  have hz := sum_skew_zero (fun i j => smallFlux f R (V i) (V j))
    (fun i j => smallFlux_swap f R (V j) (V i))
  simp only [smallFluxTest, defectTest, sum_sub_distrib, ← smul_sum, hz, smul_zero, zero_sub]

theorem sum_inner_smallFluxTest :
    (∑ i, ⟪V i, smallFluxTest f R V i⟫_ℝ) =
      -(∑ i, ⟪V i, smallMeanFlux f R (V i)⟫_ℝ) := by
  have hz := sum_skew_zero (fun i j => ⟪V i, smallFlux f R (V i) (V j)⟫_ℝ)
    (fun i j => by dsimp only; rw [smallFlux_swap f R (V i) (V j), inner_neg_right, neg_neg,
      smallFlux_radial])
  simp only [smallFluxTest, defectTest, inner_sub_right, real_inner_smul_right, inner_sum,
    sum_sub_distrib, ← mul_sum, hz, mul_zero, zero_sub]

/-- The numerator for the slope is the weighted regression numerator
after cancelling every interaction between distinct particles. -/
def slopeNumerator :=
  ⟪velocityCenter V, ∑ i, smallMeanFlux f R (V i)⟫_ℝ -
    ∑ i, ⟪V i, smallMeanFlux f R (V i)⟫_ℝ

theorem testSlope_smallFluxTest (hN : 0 < N) :
    testSlope V (smallFluxTest f R V) = (weightedSpread V)⁻¹ * slopeNumerator f R V := by
  let w := particleWeights V
  let y := scaleTest w⁻¹ (smallFluxTest f R V)
  have he (i : Fin N) : w i • y i = smallFluxTest f R V i :=
    smul_inv_smul₀ (particleWeights_pos V i).ne' _
  have hn : weightedPairing w (centered w V) (centered w y) = slopeNumerator f R V := by
    change (∑ i, w i * ⟪centered w V i, centered w y i⟫_ℝ) = _
    simp only [centered_apply w y, inner_sub_right, mul_sub, sum_sub_distrib]
    have hs : (∑ i, w i * ⟪centered w V i, weightedMean w y⟫_ℝ) = 0 := by
      rw [show (∑ i, w i * ⟪centered w V i, weightedMean w y⟫_ℝ) =
        ⟪∑ i, w i • centered w V i, weightedMean w y⟫_ℝ by simp only [sum_inner, real_inner_smul_left],
        centered_sum_zero hN (particleWeights_pos V), inner_zero_left]
    rw [hs, sub_zero]
    simp only [← real_inner_smul_right, he]
    simp only [centered_apply, inner_sub_left, sum_sub_distrib,
      ← inner_sum, sum_smallFluxTest, sum_inner_smallFluxTest, inner_neg_right]
    unfold slopeNumerator velocityCenter w
    ring
  change (weightedPairing w (centered w V) (centered w V))⁻¹ *
    weightedPairing w (centered w V) (centered w y) = _
  rw [hn]
  simp only [weightedPairing, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq,
    centered_apply, w, weightedSpread, velocityCenter]

theorem testShift_smallFluxTest :
    testShift V (smallFluxTest f R V) =
      (weightTotal V)⁻¹ • (-(∑ i, smallMeanFlux f R (V i))) -
        testSlope V (smallFluxTest f R V) • velocityCenter V := by
  let w := particleWeights V
  let y := scaleTest w⁻¹ (smallFluxTest f R V)
  have he (i : Fin N) : w i • y i = smallFluxTest f R V i :=
    smul_inv_smul₀ (particleWeights_pos V i).ne' _
  change (weightTotal V)⁻¹ • (∑ i, w i • y i) - testSlope V (smallFluxTest f R V) •
    velocityCenter V = _
  simp only [he, sum_smallFluxTest]

/-- The parallel component of the small-velocity defect test. -/
def parallelFlux : Configuration N := parallelTest V (smallFluxTest f R V)

theorem parallelFlux_eq (hN : 0 < N) (i : Fin N) :
    parallelFlux f R V i = particleWeights V i •
      ((weightTotal V)⁻¹ • (-(∑ j, smallMeanFlux f R (V j))) +
        ((weightedSpread V)⁻¹ * slopeNumerator f R V) • (V i - velocityCenter V)) := by
  rw [parallelFlux, parallelTest_apply, testShift_smallFluxTest, testSlope_smallFluxTest f R V hN]
  module

end FengWangKac
