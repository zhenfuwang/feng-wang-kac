import FengWangKac.Kernel

/-!
# The centered double sum in Proposition 5.8

A cross-product expansion avoids a choice of eigenbasis. The mixed term is
a sum of squares of weighted vector moments minus the square of a trace.
The trace vanishes by the last projection condition.
-/

noncomputable section
open scoped InnerProductSpace
open Finset

namespace FengWangKac

variable {N : ℕ} (w : Fin N → ℝ) (v p : Configuration N)

private theorem inner_sum_nonneg (x : Configuration N) :
    0 ≤ ∑ i, ∑ j, w i * w j * ⟪x i, x j⟫_ℝ := by
  have h := sq_nonneg ‖∑ i, w i • x i‖
  rw [← real_inner_self_eq_norm_sq, sum_inner] at h
  simpa only [inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_assoc, mul_left_comm, mul_comm] using h

private theorem mixed_nonneg
    (htrace : ∑ i, w i * ⟪v i, p i⟫_ℝ = 0) :
    0 ≤ ∑ i, ∑ j, w i * w j * ⟪cross (v i) (p j), cross (v j) (p i)⟫_ℝ := by
  have hgram : 0 ≤ ∑ i, ∑ j, w i * w j * (⟪v i, v j⟫_ℝ * ⟪p j, p i⟫_ℝ) := by
    have h := Finset.sum_nonneg (s := Finset.univ) fun (k : Fin 3) _ =>
      inner_sum_nonneg w (fun i => p i k • v i)
    rw [sum_comm] at h
    simp_rw [show ∀ i : Fin N,
        (∑ k : Fin 3, ∑ j, w i * w j * ⟪p i k • v i, p j k • v j⟫_ℝ) =
        ∑ j, ∑ k : Fin 3, w i * w j * ⟪p i k • v i, p j k • v j⟫_ℝ
        from fun _ => sum_comm] at h
    exact h.trans_eq (by
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      rw [EuclideanSpace.inner_eq_star_dotProduct (p j), star_trivial, dotProduct,
        mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [real_inner_smul_left, real_inner_smul_right]
      change _ = w i * w j * (⟪v i, v j⟫_ℝ * (p i k * p j k))
      ring)
  have hzero : (∑ i, ∑ j, w i * w j * (⟪v i, p i⟫_ℝ * ⟪p j, v j⟫_ℝ)) = 0 := by
    calc
      _ = (∑ i, w i * ⟪v i, p i⟫_ℝ) * ∑ j, w j * ⟪p j, v j⟫_ℝ := by
        rw [sum_mul]
        simp only [mul_sum, mul_assoc, mul_left_comm]
      _ = 0 := by rw [htrace, zero_mul]
  simp only [cross_inner, mul_sub, sum_sub_distrib, hzero, sub_zero]
  exact hgram

/-- The ordered contribution of one half of a symmetric pair. -/
private def pairPart (a b c d : Velocity) : ℝ :=
  ‖a‖ ^ 2 + ‖b‖ ^ 2 + ⟪a, d⟫_ℝ + ⟪b, c⟫_ℝ - 2 * ⟪a, b + c⟫_ℝ

private theorem pair_identity (a b c d : Velocity) :
    ‖a - c - (b - d)‖ ^ 2 = pairPart a b c d + pairPart d c b a := by
  simp only [pairPart, norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_add_right]
  rw [real_inner_comm a d, real_inner_comm b c, real_inner_comm c d, real_inner_comm b d]
  ring

private theorem mixed_centered {v p : Configuration N}
    (hv : ∑ i, w i • v i = 0) (hp : ∑ i, w i • p i = 0)
    (i : Fin N) :
    ∑ j, w i * w j * (2 * ⟪cross (v i) (p i), cross (v i) (p j) + cross (v j) (p i)⟫_ℝ) = 0 := by
  have h₁ : ∑ j, w j • cross (v i) (p j) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (fun z => cross (v i) z) hp
  have h₂ : ∑ j, w j • cross (v j) (p i) = 0 := by
    have h := congrArg (fun z => cross.flip (p i) z) hv
    simpa only [map_sum, map_smul, LinearMap.flip_apply, map_zero] using h
  calc
    _ = 2 * w i * ⟪cross (v i) (p i),
        ∑ j, w j • (cross (v i) (p j) + cross (v j) (p i))⟫_ℝ := by
      rw [inner_sum, mul_sum]
      apply sum_congr rfl; intro j _
      rw [real_inner_smul_right]; ring
    _ = 0 := by simp only [smul_add, sum_add_distrib, h₁, h₂, add_zero, inner_zero_right, mul_zero]

/-- After centering, the weighted pair form dominates the sum of the
one-particle covariance forms, even for configurations with repeated points. -/
theorem centered_cross_bound (hw : ∀ i, 0 ≤ w i)
    (hv : ∑ i, w i • v i = 0) (hp : ∑ i, w i • p i = 0)
    (htrace : ∑ i, w i * ⟪v i, p i⟫_ℝ = 0) :
    2 * (∑ i, ∑ j, w i * w j * ‖cross (v i) (p j)‖ ^ 2) ≤
      ∑ i, ∑ j, w i * w j * ‖cross (v i - v j) (p i - p j)‖ ^ 2 := by
  let r (i j : Fin N) := cross (v i) (p j)
  let f (i j : Fin N) := w i * w j * pairPart (r i i) (r i j) (r j i) (r j j)
  have heq (i j : Fin N) :
      w i * w j * ‖cross (v i - v j) (p i - p j)‖ ^ 2 = f i j + f j i := by
    simp only [map_sub, LinearMap.sub_apply]
    unfold f r
    rw [pair_identity, mul_add, mul_comm (w j) (w i)]
  have hflip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  simp only [heq, sum_add_distrib, hflip, ← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hdiag : 0 ≤ ∑ i, ∑ j, w i * w j * ‖cross (v i) (p i)‖ ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  simp only [f, r, pairPart, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib,
    mixed_centered w hv hp, sub_zero]
  exact (le_add_of_nonneg_left hdiag).trans
    ((le_add_of_nonneg_right (inner_sum_nonneg w (fun i => cross (v i) (p i)))).trans
      (le_add_of_nonneg_right (mixed_nonneg w v p htrace)))

end FengWangKac
