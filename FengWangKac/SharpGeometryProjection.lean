import FengWangKac.SharpGeometryGram

/-!
# Conservation laws and the anisotropic projection

The residual of the weighted affine projection has vanishing affine
moments. Two tests with identical moments therefore give the same
pairing with the affine part of any vector of particle gradients.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp

variable {N : ℕ}

def modeSum (V C : Configuration N) : AffineMode :=
  ∑ i, pullback (V i) (C i)

def projectedMode (V p : Configuration N) : AffineMode :=
  WithLp.toLp 2 (projectionShift (particleWeights V) V p,projectionSlope (particleWeights V) V p)

theorem projected_eq_affine (V p : Configuration N) (i : Fin N) :
    projected (particleWeights V) V p i = p i - affine (V i) (projectedMode V p) := by
  rw [projected_apply,affine_apply,← sub_sub]
  rfl

theorem projected_balance (hN : 0 < N) (V p : Configuration N) :
    modeSum V (fun i => weight (V i) • projected (particleWeights V) V p i) = 0 := by
  let Y := projected (particleWeights V) V p
  apply modeCoordinates.injective
  apply Prod.ext
  · change translation (modeSum V (fun i => weight (V i) • Y i)) = 0
    rw [modeSum,map_sum]
    simp only [pullback_apply]
    exact projected_sum_zero hN (particleWeights_pos V) V p
  · change dilation (modeSum V (fun i => weight (V i) • Y i)) = 0
    rw [modeSum,map_sum]
    simp only [pullback_apply,real_inner_smul_right]
    exact projected_orthogonal hN (particleWeights_pos V) V p

theorem modeSum_inner (V C : Configuration N) (q : AffineMode) :
    ⟪q,modeSum V C⟫_ℝ = ∑ i, ⟪affine (V i) q,C i⟫_ℝ := by
  simp only [modeSum,inner_sum,inner_pullback]

theorem parallel_pairing (V p C : Configuration N) :
    (∑ i, ⟪p i - projected (particleWeights V) V p i,C i⟫_ℝ) =
      ⟪projectedMode V p,modeSum V C⟫_ℝ := by
  simp only [modeSum_inner,projected_eq_affine,sub_sub_cancel]

theorem parallel_pairing_eq (V p C D : Configuration N) (h : modeSum V C = modeSum V D) :
    (∑ i, ⟪p i - projected (particleWeights V) V p i,C i⟫_ℝ) =
      ∑ i, ⟪p i - projected (particleWeights V) V p i,D i⟫_ℝ := by
  rw [parallel_pairing,parallel_pairing,h]

theorem projected_gram (V p : Configuration N) (q : AffineMode)
    (hq : modeSum V (fun i => weight (V i) • (p i - affine (V i) q)) = 0) :
    gram V q = (N:ℝ)⁻¹ • modeSum V (fun i => weight (V i) • p i) := by
  simp only [modeSum,smul_sub,map_sub,sum_sub_distrib,sub_eq_zero] at hq
  rw [gram_apply,← hq]
  rfl

theorem projected_unique (V p : Configuration N) (hN : 0 < N) (he : 0 < ell V)
    (q : AffineMode) (hq : modeSum V (fun i => weight (V i) • (p i - affine (V i) q)) = 0) :
    q = projectedMode V p := by
  have h := projected_balance hN V p
  simp only [projected_eq_affine] at h
  have hl := gram_lower V (q - projectedMode V p)
  rw [map_sub,projected_gram V p q hq,projected_gram V p _ h,sub_self,inner_zero_right] at hl
  by_contra hn
  exact (mul_pos he (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))).not_ge hl

theorem coercivity_affine (V p : Configuration N) (hN : 0 < N) (he : 0 < ell V)
    (q : AffineMode) (hq : modeSum V (fun i => weight (V i) • (p i - affine (V i) q)) = 0) :
    ell V ^ 3 * (∑ i, metricSq (V i) (p i - affine (V i) q)) ≤ 7 * collisionForm V p := by
  rw [projected_unique V p hN he q hq]
  simpa only [projected_eq_affine] using coercivity_ell V p hN he

end FengWangKac.Sharp
