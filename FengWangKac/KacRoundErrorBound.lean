import FengWangKac.KacRoundErrorCancel

/-!
# Pointwise control of the angular commutator

The weight increment contributes one power of the mollification radius.
It cancels the inverse radius from the angular derivative. The resulting
majorant is a fixed multiple of a radial probability density.
-/

noncomputable section
open MeasureTheory Set

namespace FengWangKac.KacRoundError

open KacAngular

variable {N : ℕ} {L : Set (Configuration N)} {i j : Fin N}

theorem kernel_bound (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) (k : Fin 3) :
    ∃ B > (0 : ℝ), ∀ (n : ℕ) (V : Configuration N),
      (∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) → ∀ W,
      |errorKernel i j k n V W| ≤ B * roundMajor n (V-W) := by
  obtain ⟨C,hC,hg⟩ := roundBump_gradient_bound N
  obtain ⟨M,hM,hm⟩ := uniform_increment hL hs hij
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn (field i j k).continuous.continuousOn
  let R := |B| + 1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨2 * C * R * M,by positivity,fun n V hb W => ?_⟩
  have hz := roundMajor_nonneg n (V-W)
  by_cases hw : W ∈ tsupport (shifted n V)
  · have hV := hb V (by rw [sub_self,norm_zero]; positivity)
    have hr : ‖field i j k V‖ ≤ R :=
      (hB V hV).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    have he : |dKernel i j k n V W| ≤
        2 * (C * ((n : ℝ) + 1) * roundMajor n (V-W)) * R := by
      rw [dKernel_inner]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ hr (norm_nonneg _) (by positivity))
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hg _ _ i) (hg _ _ j))
    have hinc := (hm V _ hb W (shift_support hw)).trans
      (mul_le_mul_of_nonneg_left (shift_support hw) hM.le)
    rw [errorKernel,abs_mul]
    refine (mul_le_mul he hinc (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · rw [errorKernel,dKernel_zero hw,zero_mul,abs_zero]
    positivity

end FengWangKac.KacRoundError
