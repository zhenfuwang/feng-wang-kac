import FengWangKac.Coercivity
import FengWangKac.MacroscopicCoercivity

/-!
# Tangential control by the Coulomb form

Average the pair cross product in one label. The two mixed terms vanish
after centering. The remaining diagonal contribution has a nonnegative
pairing after summation.
-/

noncomputable section
open Finset Real
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {N : ℕ}

private theorem cross_average (w : Fin N → ℝ) (x y : Configuration N)
    (hx : ∑ i, w i • x i = 0) (hy : ∑ i, w i • y i = 0) (i : Fin N) :
    (∑ j, w j • cross (x i - x j) (y i - y j)) =
      (∑ j, w j) • cross (x i) (y i) + ∑ j, w j • cross (x j) (y j) := by
  have h₁ : ∑ j, w j • cross (x i) (y j) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (cross (x i)) hy
  have h₂ : ∑ j, w j • cross (x j) (y i) = 0 := by
    simpa only [map_sum, map_smul, LinearMap.flip_apply, map_zero] using
      congrArg (cross.flip (y i)) hx
  simp only [map_sub,LinearMap.sub_apply,smul_sub,sum_sub_distrib,h₁,h₂,sub_zero,zero_sub,
    sub_neg_eq_add,sum_smul]

theorem centered_tangent (w : Fin N → ℝ) (x y : Configuration N)
    (hw : ∀ i, 0 ≤ w i) (hx : ∑ i, w i • x i = 0) (hy : ∑ i, w i • y i = 0) :
    (∑ i, w i) * (∑ i, w i * ‖cross (x i) (y i)‖ ^ 2) ≤
      ∑ i, ∑ j, w i * w j * ‖cross (x i - x j) (y i - y j)‖ ^ 2 := by
  let r (i : Fin N) := cross (x i) (y i)
  let S := ∑ i, w i • r i
  have hi (i : Fin N) :
      (∑ j, w j) * (w i * ‖r i‖ ^ 2) + 2 * ⟪w i • r i,S⟫_ℝ ≤
        ∑ j, w i * w j * ‖cross (x i - x j) (y i - y j)‖ ^ 2 := by
    let d (j : Fin N) := cross (x i - x j) (y i - y j)
    have he : (∑ j, w j • d j) = (∑ j, w j) • r i + S := cross_average w x y hx hy i
    have h (j : Fin N) : w i * (2 * ⟪r i,w j • d j⟫_ℝ - w j * ‖r i‖ ^ 2) ≤
        w i * w j * ‖d j‖ ^ 2 := by
      have hh := sq_nonneg ‖r i - d j‖
      rw [norm_sub_sq_real] at hh
      rw [real_inner_smul_right]
      linarith only [mul_nonneg (mul_nonneg (hw i) (hw j)) hh]
    have hh := sum_le_sum (s := univ) fun j _ => h j
    rw [← mul_sum,sum_sub_distrib,← mul_sum,← inner_sum,he,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,← sum_mul] at hh
    rw [real_inner_smul_left]
    exact le_trans (le_of_eq (by ring)) hh
  have h := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_inner,show (∑ i, w i • r i) = S from rfl,
    real_inner_self_eq_norm_sq] at h
  exact (le_add_of_nonneg_right (by positivity)).trans h

end FengWangKac.Sharp
