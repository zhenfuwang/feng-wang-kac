import FengWangKac.CollisionIntegrability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp

/-!
# Cancellation of one inverse power at collisions

For a smooth compactly supported numerator that vanishes on the collision
diagonal, the mean value estimate gains one power of the relative velocity.
The resulting inverse-square singularity is locally integrable in dimension three.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {i j : Fin N} {g : Configuration N → ℝ}

/-- Moving the i-th particle to the velocity of the j-th particle changes
the configuration by at most their separation in the product norm. -/
theorem norm_sub_update_collision (V : Configuration N) (i j : Fin N) :
    ‖V - Function.update V i (V j)‖ ≤ ‖V i - V j‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  by_cases hk : k = i
  · simp [hk]
  · simp [Function.update_of_ne hk]

/-- Compact support bounds the derivative globally. Apply the mean value
estimate between V and the configuration obtained by moving particle i to j. -/
theorem collision_vanishing_bound (hij : i ≠ j) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (hz : ∀ V, V i = V j → g V = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V, ‖g V‖ ≤ C * ‖V i - V j‖ := by
  obtain ⟨C, hC⟩ := hg.lipschitzWith_of_hasCompactSupport hk (by simp)
  refine ⟨C, C.coe_nonneg, fun V => ?_⟩
  have hw : g (Function.update V i (V j)) = 0 :=
    hz _ (by simp [Function.update_of_ne hij.symm])
  have h := hC.norm_sub_le V (Function.update V i (V j))
  rw [hw, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_update_collision V i j) C.coe_nonneg)

/-- Integrability of a cancelled inverse cube in the Kac generator. -/
theorem integrable_cancelled_inverse_cube (hij : i ≠ j) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (hz : ∀ V, V i = V j → g V = 0) :
    Integrable (fun V => (‖V i - V j‖ ^ 3)⁻¹ * g V) := by
  obtain ⟨C, _, hC⟩ := collision_vanishing_bound hij hg hk hz
  have hsub : Function.support (fun V => (‖V i - V j‖ ^ 3)⁻¹ * g V) ⊆ tsupport g := by
    intro V hv
    exact subset_tsupport g (show g V ≠ 0 from fun h => hv (by simp [h]))
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  have hi := integrableOn_inverse_square_separation hij
    (show IsCompact (tsupport g) from hk)
  have hm : Measurable (fun V : Configuration N => (‖V i - V j‖ ^ 3)⁻¹) := by fun_prop
  refine (hi.const_mul C).mono' (hm.mul hg.continuous.measurable).aestronglyMeasurable ?_
  filter_upwards with V
  have hnonneg : 0 ≤ (‖V i - V j‖ ^ 3)⁻¹ := by positivity
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  refine (mul_le_mul_of_nonneg_left (hC V) hnonneg).trans_eq ?_
  by_cases hx : ‖V i - V j‖ = 0
  · simp [hx]
  field_simp

end FengWangKac
