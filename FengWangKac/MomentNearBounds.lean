import FengWangKac.MomentNearIntegrability
import FengWangKac.MomentNearSections

/-!
# Absolute bounds for the three short-range pair kernels

All three estimates use the same translated inverse square. The
constants here are needed only for Fubini's theorem.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

variable {G H : ℝ} {f : Velocity → ℝ}

private theorem local_gradient (h : FluxBounds f G H) (v w : Velocity) :
    ‖logGradient f w‖ * ‖v-w‖⁻¹ ≤ 2 * G * bracket v * dominant (v-w) := by
  have hG := h.gradient_nonneg
  have hv := bracket_pos v
  have h₁ := bracket_le_dist_add w v
  rw [norm_sub_rev w v] at h₁
  have h₂ : ‖v-w‖ * ‖v-w‖⁻¹ ≤ bracket v * dominant (v-w) :=
    (mul_inv_le_one (a := ‖v-w‖)).trans (one_le_mul_of_one_le_of_one_le (bracket_ge_one v) (dominant_one _))
  refine (mul_le_mul_of_nonneg_right
    ((h.gradient w).trans (mul_le_mul_of_nonneg_left h₁ hG)) (by positivity : 0 ≤ ‖v-w‖⁻¹)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ hG,
    mul_le_mul_of_nonneg_left (dominant_inv (v-w)) (mul_nonneg hG hv.le)]

theorem bridge_bound (n : ℕ) (h : FluxBounds f G H) (v w : Velocity) :
    |bridge n f v w| ≤ (2 * G + 2) * bracket v ^ (n+4) * dominant (v-w) := by
  have hG := h.gradient_nonneg
  have hv := bracket_pos v
  have hz := dominant_pos (v-w)
  have h₁ := (dominant_coulomb v (v-w) (logGradient f w)).trans
    (mul_le_mul_of_nonneg_left (local_gradient h v w) hv.le)
  have h₂ := (dominant_drift v (v-w)).trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0:ℕ))) hz.le)
  have hc : |column f v w| ≤ (2 * G + 2) * bracket v ^ 2 * dominant (v-w) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₁,h₂]
  rw [bridge,mul_assoc,abs_mul,abs_of_nonneg (fluxCutoff_nonneg _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (fluxCutoff_le_one _ _)).trans ?_
  rw [abs_mul,abs_of_pos (pow_pos hv _)]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ bracket v ^ (n+2))).trans_eq ?_
  ring

theorem nearScore_bound (n : ℕ) (h : FluxBounds f G H) (v w : Velocity) :
    |nearScore n f v w| ≤ (3 * G + 5 * H) * bracket v ^ (n+5) * dominant (v-w) := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hv := bracket_pos v
  have hi : |⟪v,collisionFlux f v w⟫_ℝ| ≤ bracket v * ((3 * G + 5 * H) * bracket v ^ 2) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_le_bracket v)
      ((h.flux_le _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
      (norm_nonneg _) hv.le)
  rw [nearScore,mul_assoc,abs_mul,abs_neg,abs_of_nonneg (fluxCutoff_nonneg _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (fluxCutoff_le_one _ _)).trans ?_
  rw [abs_mul,abs_of_pos (pow_pos hv _)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ bracket v ^ (n+2))).trans ?_
  exact le_trans (le_of_eq (by ring)) (le_mul_of_one_le_right (by positivity) (dominant_one _))

theorem nearDirected_bound (n : ℕ) (v w : Velocity) :
    |nearDirected n v w| ≤ ((n:ℝ) + 8) * bracket v ^ (n+3) * dominant (v-w) := by
  have hv := bracket_pos v
  have hz := dominant_pos (v-w)
  have h₁ : |⟪v,coulomb (v-w) v⟫_ℝ| ≤ bracket v ^ 2 * dominant (v-w) := by
    refine (dominant_coulomb v (v-w) v).trans ?_
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_le_bracket v) (dominant_inv _) (by positivity) hv.le) hv.le
  have h₂ : |2 / ‖v-w‖| ≤ 2 * dominant (v-w) := by
    rw [abs_of_nonneg (by positivity),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (dominant_inv _) zero_le_two
  rw [nearDirected,abs_mul,abs_of_nonneg (fluxCutoff_nonneg _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (fluxCutoff_le_one _ _)).trans ?_
  rw [directed_eq]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul (bracket v ^ _),abs_mul (4 * _),
    abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+2)*bracket v ^ n),
    abs_of_nonneg (by positivity : 0 ≤ bracket v ^ (n+2)),
    abs_of_nonneg (by positivity : 0 ≤ 4 * bracket v ^ (n+2))]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    (mul_le_mul_of_nonneg_left (dominant_drift v (v-w)) (by positivity))) ?_
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (bracket_ge_one v) (by omega : n+2 ≤ n+3)) hz.le
  have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)+4)
  simp only [pow_add] at hh ⊢
  linarith only [hh]

end FengWangKac.MomentGrowth
