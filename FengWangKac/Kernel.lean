import FengWangKac.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Coulomb kernel and its collision form

The coefficient in Section 1.1 acts on vectors. Its quadratic form is the
cross-product expression used in Section 5.2. We set the kernel to zero
at coincidence, and do not take a reciprocal inequality there.
-/

noncomputable section
open scoped InnerProductSpace Matrix

namespace FengWangKac

/-- Transport the usual cross product to Euclidean three-space. -/
def cross : Velocity →ₗ[ℝ] Velocity →ₗ[ℝ] Velocity :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  LinearMap.mk₂ ℝ (fun x y => e.symm (crossProduct (e x) (e y)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

@[simp] theorem cross_self_eq_zero (v : Velocity) : cross v v = 0 := by
  simp [cross]

theorem cross_inner (x y z r : Velocity) :
    ⟪cross x y, cross z r⟫_ℝ = ⟪x, z⟫_ℝ * ⟪y, r⟫_ℝ - ⟪x, r⟫_ℝ * ⟪y, z⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (z.ofLp ⨯₃ r.ofLp) ⬝ᵥ (x.ofLp ⨯₃ y.ofLp) = _
  rw [cross_dot_cross]
  ring

theorem cross_norm_sq (z p : Velocity) :
    ‖cross z p‖ ^ 2 = ‖z‖ ^ 2 * ‖p‖ ^ 2 - ⟪z, p⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, cross_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm z p, sq ⟪z, p⟫_ℝ]

/-- Action of the Landau coefficient for γ = -3. -/
def coulomb (z p : Velocity) : Velocity :=
  ‖z‖⁻¹ • (p - (⟪z, p⟫_ℝ / ‖z‖ ^ 2) • z)

@[simp] theorem coulomb_zero (p : Velocity) : coulomb 0 p = 0 := by simp [coulomb]

theorem coulomb_symmetric (z p q : Velocity) :
    ⟪p, coulomb z q⟫_ℝ = ⟪coulomb z p, q⟫_ℝ := by
  rw [coulomb, coulomb, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm z p]
  ring

@[simp] theorem coulomb_radial (z : Velocity) : coulomb z z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  simp [coulomb, real_inner_self_eq_norm_sq, hz]

theorem coulomb_orthogonal (z p : Velocity) : ⟪z, coulomb z p⟫_ℝ = 0 := by
  rw [coulomb_symmetric, coulomb_radial, inner_zero_left]

theorem coulomb_quadratic (z p : Velocity) :
    ⟪p, coulomb z p⟫_ℝ = ‖cross z p‖ ^ 2 / ‖z‖ ^ 3 := by
  by_cases hz : z = 0
  · simp [hz]
  have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [coulomb, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_comm z p, real_inner_self_eq_norm_sq, cross_norm_sq]
  field_simp

theorem coulomb_nonneg (z p : Velocity) : 0 ≤ ⟪p, coulomb z p⟫_ℝ := by
  rw [coulomb_quadratic]
  positivity

/-- Weight η from Section 5.2. -/
def weight (v : Velocity) : ℝ := (bracket v ^ 3)⁻¹

theorem weight_pos (v : Velocity) : 0 < weight v := inv_pos.mpr (pow_pos (bracket_pos v) _)

theorem norm_sub_le_brackets (v w : Velocity) : ‖v - w‖ ≤ bracket v * bracket w := by
  apply (norm_sub_le v w).trans
  have h : 0 ≤ bracket v * bracket w := (mul_pos (bracket_pos _) (bracket_pos _)).le
  apply le_of_sq_le_sq _ h
  rw [mul_pow, bracket_sq, bracket_sq]
  nlinarith [sq_nonneg (1 - ‖v‖ * ‖w‖)]

/-- Pairwise lower bound, valid also on the collision diagonal. -/
theorem weighted_cross_le_coulomb (v w p : Velocity) :
    weight v * weight w * ‖cross (v - w) p‖ ^ 2 ≤ ⟪p, coulomb (v - w) p⟫_ℝ := by
  rw [coulomb_quadratic]
  by_cases h : v - w = 0
  · simp [h]
  have hn : 0 < ‖v - w‖ ^ 3 := pow_pos (norm_pos_iff.mpr h) _
  have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_brackets v w) 3
  rw [mul_pow] at hle
  rw [weight, weight, ← mul_inv, div_eq_mul_inv, mul_comm (‖cross _ _‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using
    (one_div_le_one_div_of_le hn hle)) (sq_nonneg _)

end FengWangKac
