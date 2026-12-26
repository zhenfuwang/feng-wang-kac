import FengWangKac.SharpSkewApproximation

/-!
# Polynomial dual estimates for the skew correction

All bounds are uniform in the first velocity. The second velocity
enters through the fourth power of its Japanese bracket.
-/

noncomputable section
open Real
open scoped InnerProductSpace
namespace FengWangKac.Sharp.Skew

variable {f : Velocity → ℝ} {G H : ℝ}

theorem norm_divK (v w : Velocity) : bracket v ^ 3 * ‖divK v w‖ ≤ 8 * bracket w := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have hg : ‖gradient weight v‖ ≤ 3 / bracket v ^ 4 := by
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact norm_fderiv_weight _
  have h₁ : ‖⟪gradient weight v,w⟫_ℝ • v‖ ≤ 3 / bracket v ^ 4 * bracket w * bracket v := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hg (norm_le_bracket w) (norm_nonneg _) (by positivity)))
      (norm_le_bracket v) (norm_nonneg _) (by positivity)
  have h₂ : ‖(⟪gradient weight v,v⟫_ℝ + 2 * weight v) • w‖ ≤
      (3 / bracket v ^ 4 * bracket v + 2 * weight v) * bracket w := by
    have h := weight_pos v
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      (norm_le_bracket w) (norm_nonneg _) (by positivity)
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hg (norm_le_bracket v) (norm_nonneg _) (by positivity))
    · exact (abs_of_pos (by positivity)).le
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    (pow_nonneg hv.le 3)).trans_eq ?_
  rw [weight]
  field_simp
  ring

theorem divK_dual (v w : Velocity) : dualSq v (divK v w) ≤ (8 * bracket w)^2 := by
  have hv := one_le_pow₀ (bracket_ge_one v) (n := 3)
  have h := pow_le_pow_left₀ (by positivity) (norm_divK v w) 2
  rw [mul_pow] at h
  exact (dualSq_le _ _).trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ hv (by decide : 2 ≠ 0))
    (sq_nonneg _)).trans h)

private theorem norm_B (h : FluxBounds f G H) (v w : Velocity) :
    bracket v * ‖B f v w‖ ≤ (42*G + 10*H) * bracket w ^ 4 := by
  have hg := h.gradient_nonneg
  have hh := h.hessian_nonneg
  have hw := bracket_pos w
  have hy := bracket_ge_one w
  have hv := bracket_pos v
  have hK : bracket v * ‖K v w (logGradient f v)‖ ≤ 2*G * bracket w := by
    apply le_of_mul_le_mul_left _ hv
    rw [← mul_assoc,← sq]
    exact (norm_K _ _ _).trans ((mul_le_mul_of_nonneg_left (h.gradient v)
      (by positivity)).trans_eq (by ring))
  rw [B]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hv.le).trans ?_
  linarith only [approximation h v w,hK,mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy (by decide : 3 ≤ 4)) (show 0 ≤ 40*G+10*H by positivity),
    mul_le_mul_of_nonneg_left (le_self_pow₀ hy (by decide : 4 ≠ 0)) hg]

private theorem radial_B (h : FluxBounds f G H) (v w : Velocity) :
    bracket v * |⟪v,B f v w⟫_ℝ| ≤ (42*G + 10*H) * bracket w ^ 4 := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have hg := h.gradient_nonneg
  have ha := (abs_real_inner_le_norm w (collisionFlux f v w - A0 v (logGradient f v))).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket w) (norm_nonneg _))
  have hk : bracket v * |weight v * ⟪v-w,logGradient f v⟫_ℝ| ≤ G * bracket w := by
    rw [abs_mul,abs_of_pos (weight_pos _),weight]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_sub_le_brackets v w)
        (h.gradient v) (norm_nonneg _) (by positivity))) (by positivity)) hv.le).trans_eq ?_
    field_simp
  rw [B_radial]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hv.le).trans ?_
  linarith only [hk,mul_le_mul_of_nonneg_left ha hv.le,
    mul_le_mul_of_nonneg_left (approximation h v w) hw.le,
    mul_le_mul_of_nonneg_left (le_self_pow₀ (bracket_ge_one w) (by decide : 4 ≠ 0)) hg,
    mul_nonneg hg (pow_nonneg hw.le 4)]

theorem B_dual (h : FluxBounds f G H) (v w : Velocity) :
    dualSq v (B f v w) ≤ ((84*G + 20*H) * bracket w ^ 4)^2 := by
  have hv := bracket_pos v
  have ha := pow_le_pow_left₀ (by positivity) (norm_B h v w) 2
  have hb := pow_le_pow_left₀ (by positivity) (radial_B h v w) 2
  rw [mul_pow,sq_abs] at hb
  rw [dualSq]
  refine (mul_le_mul_of_nonneg_right (le_self_pow₀ (bracket_ge_one v)
    (by decide : 2 ≠ 0)) (by positivity)).trans ?_
  linarith only [ha,hb,sq_nonneg ((42*G+10*H)*bracket w^4)]

theorem bounds (h : FluxBounds f G H) (v w p : Velocity) :
    let C := 8 + 84*G + 20*H
    dualSq v (B f v w) ≤ (C * bracket w ^ 4) ^ 2 ∧
    dualSq v (divK v w) ≤ (C * bracket w ^ 4) ^ 2 ∧
    dualSq v (K v w p) ≤ (C * bracket w ^ 4) ^ 2 * metricSq v p := by
  intro C
  have hg := h.gradient_nonneg
  have hh := h.hessian_nonneg
  have hw := bracket_pos w
  have ht := le_self_pow₀ (bracket_ge_one w) (by decide : 4 ≠ 0)
  have hc : 8 ≤ C := by unfold C; linarith
  refine ⟨(B_dual h v w).trans (pow_le_pow_left₀ (by positivity) ?_ 2),
    (divK_dual v w).trans (pow_le_pow_left₀ (by positivity) ?_ 2),
    (K_dual v w p).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ?_ 2) (metricSq_nonneg _ _))⟩
  · exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  · exact mul_le_mul hc ht hw.le (by linarith)
  · exact mul_le_mul (by linarith) ht hw.le (by linarith)

end FengWangKac.Sharp.Skew
