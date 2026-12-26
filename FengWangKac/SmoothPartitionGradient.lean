import FengWangKac.SmoothPartitionMoments

/-!
# Collision estimates for smooth functions of empirical moments

At a fixed configuration each particle derivative contains the same outer
linear functional. The difference therefore keeps the Lipschitz factor from
the inner map, which controls the Coulomb singularity without any exclusion
of the collision diagonal.
-/

noncomputable section

open Real Set Finset InnerProductSpace
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {B D : ℝ} {ψ : MacroMoments → ℝ}

theorem macroEmpirical_for_partition (V : Configuration N) :
    macroEmpirical V = (N : ℝ)⁻¹ • ∑ i, momentMap (V i) := by
  funext k
  simp only [macroEmpirical, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    momentMap, div_eq_inv_mul]

theorem smooth_macroEmpirical : ContDiff ℝ ∞ (macroEmpirical (N := N)) := by
  have hs : ContDiff ℝ ∞ (fun V : Configuration N => ∑ i, momentMap (V i)) :=
    ContDiff.sum fun i _ => smooth_momentMap.comp (by fun_prop)
  rw [funext macroEmpirical_for_partition]
  exact contDiff_const.smul hs

/-- The partial derivative of the empirical mean at particle i. -/
theorem macroEmpirical_partial (V : Configuration N) (i : Fin N) (z : MacroMoments) :
    HasFDerivAt (fun v => macroEmpirical (Function.update V i v) - z)
      ((N : ℝ)⁻¹ • fderiv ℝ momentMap (V i)) (V i) := by
  let b := ∑ j ∈ univ.erase i, momentMap (V j)
  have he (v : Velocity) : macroEmpirical (Function.update V i v) =
      (N : ℝ)⁻¹ • (momentMap v + b) := by
    rw [macroEmpirical_for_partition, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 2
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [he]
  have h := (smooth_momentMap.differentiable (by simp) (V i)).hasFDerivAt
  exact ((h.add_const b).const_smul (N : ℝ)⁻¹).sub_const z

/-- Chain rule for a smooth scalar function of the centered empirical moments. -/
theorem particleGradient_empirical (hψ : ContDiff ℝ ∞ ψ) (z : MacroMoments)
    (V : Configuration N) (i : Fin N) :
    particleGradient (fun W => ψ (macroEmpirical W - z)) i V =
      (toDual ℝ Velocity).symm ((fderiv ℝ ψ (macroEmpirical V - z)).comp
        ((N : ℝ)⁻¹ • fderiv ℝ momentMap (V i))) := by
  have hd := ((hψ.differentiable (by simp) _).hasFDerivAt.comp (V i)
    (macroEmpirical_partial V i z)).fderiv
  rw [Function.update_eq_self] at hd
  exact congrArg (toDual ℝ Velocity).symm hd

/-- Difference estimate for the two particle gradients in Section 5.3. -/
theorem particleGradient_empirical_bound (hψ : ContDiff ℝ ∞ ψ) (z : MacroMoments)
    (hD : 0 ≤ D) (hd : ∀ x, ‖fderiv ℝ ψ x‖ ≤ D)
    (hb : ∀ v w : Velocity, ‖fderiv ℝ momentMap v - fderiv ℝ momentMap w‖ ≤
      B * min ‖v - w‖ 1) (V : Configuration N) (i j : Fin N) :
    ‖particleGradient (fun W => ψ (macroEmpirical W - z)) i V -
      particleGradient (fun W => ψ (macroEmpirical W - z)) j V‖ ≤
      D * B / N * min ‖V i - V j‖ 1 := by
  rw [particleGradient_empirical hψ, particleGradient_empirical hψ, ← map_sub,
    LinearIsometryEquiv.norm_map, ← ContinuousLinearMap.comp_sub]
  erw [← smul_sub (N : ℝ)⁻¹ (fderiv ℝ momentMap (V i)) (fderiv ℝ momentMap (V j))]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  erw [norm_smul (N : ℝ)⁻¹ (fderiv ℝ momentMap (V i) - fderiv ℝ momentMap (V j)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
  refine (mul_le_mul (hd _) (mul_le_mul_of_nonneg_left (hb _ _) (by positivity))
    (by positivity) hD).trans_eq ?_
  ring

private theorem coulomb_difference_bound {z p : Velocity} {L : ℝ}
    (hp : ‖p‖ ≤ L * min ‖z‖ 1) : ⟪p, coulomb z p⟫_ℝ ≤ L ^ 2 := by
  by_cases hz : z = 0
  · simp [hz, sq_nonneg]
  have hn := norm_pos_iff.mpr hz
  have hs : min ‖z‖ 1 ^ 2 ≤ ‖z‖ := by
    rw [sq]
    exact (mul_le_of_le_one_right (le_min hn.le zero_le_one) (min_le_right _ _)).trans
      (min_le_left _ _)
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_coulomb_le z p) (norm_nonneg p)).trans ?_))
  rw [← mul_div_assoc, ← sq, div_le_iff₀ hn]
  refine (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

/-- An arbitrary family of momentum differences satisfying the pair estimate
has collision form at most L²/(2N). -/
theorem collisionForm_le_of_pair_bound (hN : 0 < N) {L : ℝ}
    (V p : Configuration N)
    (hp : ∀ i j, ‖p i - p j‖ ≤ L / N * min ‖V i - V j‖ 1) :
    collisionForm V p ≤ L ^ 2 / (2 * N) := by
  have hn : (0 : ℝ) < N := by positivity
  rw [collisionForm_ordered]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h (i j : Fin N) : pairCost V p i j ≤ (L / N) ^ 2 :=
    coulomb_difference_bound (hp i j)
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end FengWangKac
