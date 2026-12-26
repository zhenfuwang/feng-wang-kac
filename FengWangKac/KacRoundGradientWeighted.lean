import FengWangKac.KacRoundGradient
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# A weighted gradient bound for the radial mollifier

A nonnegative smooth cutoff with bounded second derivative has squared
slope bounded by a constant times its own value. This factor permits
Cauchy-Schwarz against the original mollifier even at the support edge.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff

namespace FengWangKac

open KacRound

/-- Use the upper Taylor estimate in every direction. Its discriminant
is nonpositive because the function itself is nonnegative. -/
theorem KacRound.profile_slope :
    ∃ L > (0:ℝ), ∀ x : ℝ, deriv profile x ^ 2 ≤ L * profile x := by
  have hd : ContDiff ℝ ∞ profile := profile.contDiff
  have hd' : ContDiff ℝ 1 (deriv profile) := (contDiff_infty_iff_deriv.mp hd).2.of_le (by simp)
  obtain ⟨A,hA⟩ := profile.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    (hd'.continuous_deriv le_rfl)
  let B := |A| + 1
  have hB : 0 < B := by unfold B; positivity
  have hLip (x y : ℝ) : ‖deriv profile y - deriv profile x‖ ≤ B * ‖y-x‖ := by
    apply (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd'.differentiable le_rfl z) _ (mem_univ _) (mem_univ _)
    exact fun z _ => (hA z).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨4 * B, by positivity, fun x => ?_⟩
  apply sub_nonpos.mp
  change discrim B (deriv profile x) (profile x) ≤ 0
  apply discrim_le_zero
  intro s
  let g := fun y : ℝ => profile y - deriv profile x * y
  have hg (y : ℝ) : HasDerivAt g (deriv profile y - deriv profile x) y := by
    simpa only [mul_one] using ((hd.differentiable (by simp) y).hasDerivAt.sub
      ((hasDerivAt_id' y).const_mul (deriv profile x)))
  have hh : ‖g (x+s) - g x‖ ≤ B * ‖s‖ * ‖x+s-x‖ := by
    apply (convex_closedBall x ‖s‖).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (hg y).differentiableAt) _ (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left])
    intro y hy
    rw [(hg y).deriv]
    rw [mem_closedBall,dist_eq_norm] at hy
    exact (hLip x y).trans (mul_le_mul_of_nonneg_left hy hB.le)
  rw [add_sub_cancel_left, mul_assoc, ← sq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hh
  have he := (le_abs_self _).trans hh
  unfold g at he
  linarith only [he, show 0 ≤ profile (x+s) from profile.nonneg]

variable {N : ℕ} {n : ℕ} {V : Configuration N}

private theorem roundDerivative_weighted {L : ℝ} (hL : 0 < L)
    (hs : ∀ x : ℝ, deriv profile x ^ 2 ≤ L * profile x)
    (hv : V ∈ tsupport (roundBump n)) (i : Fin N) :
    ‖roundDerivative n V • V i‖ ^ 2 ≤
      4 * L * ((n : ℝ) + 1) ^ 2 * roundBump n V * gain N ((n : ℝ) + 1) := by
  let a := (n : ℝ) + 1
  let x := a ^ 2 * (energy V - N)
  have ha : 0 < a := by unfold a; positivity
  have hc := gain_pos N ha
  have hx : 0 ≤ profile x := profile.nonneg
  have hi : ‖V i‖ ≤ 1 / a := (norm_le_pi_norm V i).trans
    (by simpa only [mem_closedBall,dist_zero_right] using roundBump_tsupport n hv)
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  change (2 * (gain N a * (deriv profile x * a ^ 2))) ^ 2 * ‖V i‖ ^ 2 ≤
    4 * L * a ^ 2 * (gain N a * profile x) * gain N a
  rw [mul_pow,mul_pow,mul_pow]
  calc
    _ ≤ 2 ^ 2 * (gain N a ^ 2 * (L * profile x * (a ^ 2) ^ 2)) * (1 / a) ^ 2 := by
      gcongr
      exact hs x
    _ = _ := by field_simp; ring

/-- The factor from the original mollifier remains explicit. -/
theorem roundBump_gradient_weighted (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ n (V : Configuration N) i,
      ‖particleGradient (roundBump n) i V‖ ^ 2 ≤
        C * ((n : ℝ) + 1) ^ 2 * roundBump n V * roundMajor n V := by
  obtain ⟨L,hL,hs⟩ := KacRound.profile_slope
  let d := Module.finrank ℝ (Configuration N)
  refine ⟨4 * L * 2 ^ d, by positivity, fun n V i => ?_⟩
  by_cases hv : V ∈ tsupport (roundBump n)
  · rw [particleGradient_roundBump,roundMajor_plateau hv]
    refine (roundDerivative_weighted hL hs hv i).trans_eq ?_
    unfold d gain
    rw [div_pow]
    field_simp
  · rw [particleGradient_zero_outside hv,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ))]
    have h₁ := roundBump_nonneg n V
    have h₂ := roundMajor_nonneg n V
    positivity

end FengWangKac
