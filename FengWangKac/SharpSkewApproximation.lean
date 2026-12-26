import FengWangKac.SharpSkew

/-!
# Replacing the pair flux by a regularized one-body coefficient

Compare the Coulomb matrices after multiplying by their respective
radii. The leftover difference of squared radii is exactly one.
-/

noncomputable section
open Real
open scoped InnerProductSpace
namespace FengWangKac.Sharp.Skew

variable {f : Velocity → ℝ} {G H : ℝ}

theorem scaled_A0 (v p : Velocity) :
    bracket v • A0 v p = p - (⟪v,p⟫_ℝ / bracket v ^ 2) • v := by
  have hv := bracket_pos v
  rw [A0_apply,smul_sub,smul_inv_smul₀ hv.ne',smul_smul,smul_smul,weight]
  congr 2
  field_simp

theorem norm_A0 (v p : Velocity) : bracket v * ‖A0 v p‖ ≤ 2 * ‖p‖ := by
  have hv := bracket_pos v
  have h₀ : bracket v * ‖A0 v p‖ = ‖bracket v • A0 v p‖ := by
    rw [norm_smul,Real.norm_of_nonneg hv.le]
  rw [h₀,scaled_A0,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_smul,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg _))) (sq_nonneg _))
    (norm_le_bracket v) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

private theorem scaled_difference {v : Velocity} (hn : 0 < ‖v‖) (p : Velocity) :
    ‖‖v‖ • coulomb v p - bracket v • A0 v p‖ ≤ ‖p‖ / bracket v ^ 2 := by
  have hv := bracket_pos v
  rw [scaled_A0,coulomb,smul_inv_smul₀ hn.ne',sub_sub_sub_cancel_left,← sub_smul]
  have he : ⟪v,p⟫_ℝ / bracket v ^ 2 - ⟪v,p⟫_ℝ / ‖v‖ ^ 2 =
      -⟪v,p⟫_ℝ / (bracket v ^ 2 * ‖v‖ ^ 2) := by
    field_simp
    rw [bracket_sq]
    ring
  rw [he,norm_smul,norm_div,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  field_simp
  linarith only [abs_real_inner_le_norm v p]

private theorem far (h : FluxBounds f G H) {v w : Velocity} (hx : 2 * bracket w < bracket v) :
    bracket v * ‖collisionFlux f v w - A0 v (logGradient f v)‖ ≤
      (40*G + 10*H) * bracket w ^ 3 := by
  have hg := h.gradient_nonneg
  have hh := h.hessian_nonneg
  have hx₀ := bracket_pos v
  have hy := bracket_ge_one w
  have hx₁ : 1 ≤ bracket v := bracket_ge_one _
  have hn : 0 < ‖v‖ := by
    have : bracket v ≤ ‖v‖ + 1 := by simpa [bracket] using bracket_le_dist_add v 0
    linarith
  have hl := h.gradient_difference v w
  have hL : ‖logGradient f v - logGradient f w‖ ≤ 3*G * ‖v-w‖ := by
    have hz : bracket v + bracket w ≤ 3 * ‖v-w‖ := by linarith only [hx,bracket_le_dist_add v w]
    exact hl.trans ((mul_le_mul_of_nonneg_left hz hg).trans_eq (by ring))
  let p := logGradient f v
  let T := collisionFlux f v w
  have h₁ : ‖v‖ * ‖T - coulomb v p‖ ≤ 17*G * bracket w := by
    have he := coulomb_difference (y := v) (q := logGradient f v) (norm_pos_iff.mp hn)
      (show 0 ≤ 3*G by positivity) hL
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,
      sub_right_comm v,sub_self,zero_sub,norm_neg] at he
    exact he.trans (by linarith only [h.gradient w,mul_le_mul_of_nonneg_left (norm_le_bracket w) hg])
  have h₂ : ‖‖v‖ • coulomb v p - bracket v • A0 v p‖ ≤ G := by
    refine (scaled_difference hn p).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    exact (h.gradient v).trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hx₁ (by decide)) hg)
  have h₃ : ‖(bracket v - ‖v‖) • T‖ ≤ (3*G+5*H) * bracket w ^ 2 := by
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (norm_le_bracket _))]
    have hs : bracket v - ‖v‖ ≤ 1 := by
      have : bracket v ≤ ‖v‖ + 1 := by simpa [bracket] using bracket_le_dist_add v 0
      linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (h.flux_right v w)
  have he : bracket v • (T - A0 v p) = (bracket v - ‖v‖) • T +
      ‖v‖ • (T - coulomb v p) + (‖v‖ • coulomb v p - bracket v • A0 v p) := by module
  have h₄ := (norm_add_le ((bracket v - ‖v‖) • T + ‖v‖ • (T - coulomb v p))
    (‖v‖ • coulomb v p - bracket v • A0 v p)).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₃ le_rfl)) h₂)
  rw [← he,norm_smul,Real.norm_of_nonneg hx₀.le,norm_smul,norm_norm] at h₄
  change bracket v * ‖T - A0 v p‖ ≤ _
  have hy₃ := pow_le_pow_right₀ hy (by decide : 2 ≤ 3)
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_left hy₃ hg,mul_le_mul_of_nonneg_left hy₃ hh,
    mul_le_mul_of_nonneg_left (le_self_pow₀ hy (by decide : 3 ≠ 0)) hg,
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hy) hg,
    mul_nonneg hg (pow_nonneg (bracket_pos w).le 3),
    mul_nonneg hh (pow_nonneg (bracket_pos w).le 3)]

theorem approximation (h : FluxBounds f G H) (v w : Velocity) :
    bracket v * ‖collisionFlux f v w - A0 v (logGradient f v)‖ ≤
      (40*G + 10*H) * bracket w ^ 3 := by
  rcases le_or_gt (bracket v) (2*bracket w) with hx | hx
  · have hg := h.gradient_nonneg
    have hh := h.hessian_nonneg
    have hy := bracket_ge_one w
    have ha := (norm_A0 v (logGradient f v)).trans (mul_le_mul_of_nonneg_left
      (h.gradient v) zero_le_two)
    have hT := mul_le_mul hx (h.flux_right v w) (norm_nonneg _) (by have := bracket_pos w; positivity)
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (bracket_pos v).le).trans ?_
    linarith only [ha,hT,mul_le_mul_of_nonneg_left hx hg,
      mul_le_mul_of_nonneg_left (le_self_pow₀ hy (by decide : 3 ≠ 0)) hg,
      mul_nonneg hg (pow_nonneg (bracket_pos w).le 3)]
  exact far h hx

end FengWangKac.Sharp.Skew
