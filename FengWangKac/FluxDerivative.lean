import FengWangKac.Flux
import Mathlib.Tactic.Module

/-!
# Difference quotients for the Coulomb flux

The second estimate of Lemma 4.4. Controlling the full difference quotient
at a fixed base point keeps the singularity at that point. The bound can
therefore also be integrated in the second variable.
-/

noncomputable section

open scoped InnerProductSpace Topology

namespace FengWangKac

private def ray (z : Velocity) := ‖z‖⁻¹ • z

private theorem norm_ray_le (z : Velocity) : ‖ray z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, ray]
  simp [ray, norm_smul, hz]

private theorem smul_ray (z : Velocity) : ‖z‖ • ray z = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [ray, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

private theorem norm_change_le (z y : Velocity) {w : Velocity} {L : ℝ}
    (hw : ‖w‖ ≤ L) :
    ‖(‖y‖ - ‖z‖) • w‖ ≤ ‖z - y‖ * L := by
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul (abs_norm_sub_norm_le z y) hw (norm_nonneg _) (norm_nonneg _)

private theorem ray_difference (z y : Velocity) :
    ‖z‖ * ‖ray z - ray y‖ ≤ 2 * ‖z - y‖ := by
  have heq : ‖z‖ • (ray z - ray y) = z - y + (‖y‖ - ‖z‖) • ray y := by
    rw [smul_sub, smul_ray, sub_smul, smul_ray]
    abel
  rw [← Real.norm_of_nonneg (norm_nonneg z), ← norm_smul, heq]
  exact (norm_add_le _ _).trans (by linarith only [norm_change_le z y (norm_ray_le y)])

private theorem projection_difference (z y p q : Velocity) :
    ‖(p - ⟪ray z, p⟫_ℝ • ray z) - (q - ⟪ray y, q⟫_ℝ • ray y)‖ ≤
      2 * ‖p - q‖ + 2 * ‖p‖ * ‖ray z - ray y‖ := by
  have h₁ : ‖⟪ray z, p⟫_ℝ • (ray z - ray y)‖ ≤ ‖p‖ * ‖ray z - ray y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_ray_le _))) (norm_nonneg _)
  have h₂ : ‖⟪ray z - ray y, p⟫_ℝ • ray y‖ ≤ ‖ray z - ray y‖ * ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_ray_le _)).trans
      (abs_real_inner_le_norm _ _)
  have h₃ : ‖⟪ray y, p - q⟫_ℝ • ray y‖ ≤ ‖p - q‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_ray_le _)).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_ray_le _)))
  have heq : ⟪ray z, p⟫_ℝ • ray z - ⟪ray y, q⟫_ℝ • ray y =
      ⟪ray z, p⟫_ℝ • (ray z - ray y) +
      (⟪ray z - ray y, p⟫_ℝ • ray y + ⟪ray y, p - q⟫_ℝ • ray y) := by
    rw [inner_sub_left, inner_sub_right]
    module
  rw [sub_sub_sub_comm, heq]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add h₂ h₃)))) |>.trans_eq ?_)
  ring

private theorem scaled_coulomb {z p : Velocity} (hp : z = 0 → p = 0) :
    ‖z‖ • coulomb z p = p - ⟪ray z, p⟫_ℝ • ray z := by
  by_cases hz : z = 0
  · simp [hz, hp hz, ray]
  rw [coulomb, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul,
    ray, real_inner_smul_left, smul_smul]
  congr 2
  ring

/-- Removing one singular denominator by the vanishing of the argument
of the coefficient. The variable point `z` may even coincide with zero. -/
theorem coulomb_difference {z y p q : Velocity} {L : ℝ} (hy : y ≠ 0)
    (hL : 0 ≤ L) (hp : ‖p‖ ≤ L * ‖z‖) :
    ‖y‖ * ‖coulomb z p - coulomb y q‖ ≤ 2 * ‖p - q‖ + 5 * L * ‖z - y‖ := by
  have hp₀ (hz : z = 0) : p = 0 := by
    rw [hz, norm_zero, mul_zero] at hp
    exact norm_le_zero_iff.mp hp
  have hT : ‖coulomb z p‖ ≤ L := by
    by_cases hz : z = 0
    · simpa [hz] using hL
    exact (norm_coulomb_le z p).trans ((div_le_iff₀ (norm_pos_iff.mpr hz)).mpr hp)
  have hproj := projection_difference z y p q
  rw [← scaled_coulomb hp₀, ← scaled_coulomb (p := q) (fun h => (hy h).elim)] at hproj
  have hterm : ‖p‖ * ‖ray z - ray y‖ ≤ L * (2 * ‖z - y‖) :=
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (ray_difference z y) hL))
  have heq : ‖y‖ • (coulomb z p - coulomb y q) =
      (‖z‖ • coulomb z p - ‖y‖ • coulomb y q) + (‖y‖ - ‖z‖) • coulomb z p := by module
  rw [← Real.norm_of_nonneg (norm_nonneg y), ← norm_smul, heq]
  refine (norm_add_le _ _).trans ((add_le_add hproj (norm_change_le z y hT)).trans ?_)
  linarith only [hterm]

namespace FluxBounds

variable {f : Velocity → ℝ} {G H : ℝ}

/-- Difference estimate centered at `v` with a fixed singularity in `w`. -/
theorem flux_difference_le (h : FluxBounds f G H) {v w : Velocity} (hne : v ≠ w)
    {x : Velocity} (hx : ‖x - v‖ ≤ 1) :
    ‖collisionFlux f x w - collisionFlux f v w‖ ≤
      30 * H * (bracket v ^ 2 + bracket w ^ 2) / ‖v - w‖ * ‖x - v‖ := by
  have hH := h.hessian_nonneg
  have h₁ := coulomb_difference (q := logGradient f v - logGradient f w)
    (sub_ne_zero.mpr hne) (by positivity) (h.gradient_difference_mvt x w)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h₁
  have hx' : bracket x ≤ 2 * bracket v := by
    linarith only [bracket_le_dist_add x v, bracket_ge_one v, hx]
  have hsq := pow_le_pow_left₀ (bracket_pos x).le hx' 2
  rw [div_mul_eq_mul_div, le_div_iff₀' (norm_sub_pos_iff.mpr hne)]
  apply h₁.trans
  have hmul := mul_nonneg hH (norm_nonneg (x - v))
  linarith only [h.gradient_difference_mvt x v, mul_le_mul_of_nonneg_right hsq hmul,
    mul_nonneg hmul (sq_nonneg (bracket w))]

/-- The velocity derivative in Lemma 4.4, away from the diagonal. -/
theorem flux_derivative_le (h : FluxBounds f G H) {v w : Velocity} (hne : v ≠ w) :
    ‖fderiv ℝ (fun x => collisionFlux f x w) v‖ ≤
      30 * H * (bracket v ^ 2 + bracket w ^ 2) / ‖v - w‖ := by
  have hH := h.hessian_nonneg
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [Metric.closedBall_mem_nhds v zero_lt_one] with x hx
  exact h.flux_difference_le hne (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)

end FluxBounds

end FengWangKac
