import FengWangKac.ContinuumMixed

/-!
# Unweighted pair coercivity by testing against one mixed field

For the difference field P and off-diagonal field B, positivity of
‖P + B‖² yields a lower bound on ‖P‖². In the expansion of the mixed
term the diagonal fields disappear under integration by centering.
The remaining tensor contribution has the right sign, so the
covariance gap alone controls the full Fisher integral.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Continuum

variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D : ℝ}

private theorem inner_mean_zero {g : Velocity → Velocity}
    (hi : Integrable (fun v => f v • g v)) (hz : (∫ v, f v • g v) = 0)
    (L : Velocity →ₗ[ℝ] Velocity) (x : Velocity) :
    (∫ v, ⟪x,L (g v)⟫_ℝ * f v) = 0 := by
  let A := (innerSL ℝ x).comp L.toContinuousLinearMap
  have he := A.integral_comp_comm hi
  rw [hz,map_zero] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with v
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

private theorem first_zero (h : Data f p D) (hz : Centered f p) :
    (∫ z, pairInner f (diagonal p) (offDiagonal p) z ∂volume.prod volume) = 0 := by
  have he (v : Velocity) : (∫ w, pairInner f (diagonal p) (offDiagonal p) (v,w)) = 0 := by
    have hw := inner_mean_zero h.score_int hz.score (cross v) (cross v (p v))
    rw [← mul_zero (f v),← hw,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp only [pairInner,diagonal,offDiagonal]
    ring
  rw [integral_prod _ (h.pairInner_int h.diagonal_growth h.offDiagonal_growth)]
  simp_rw [he,integral_zero]

private theorem second_zero (h : Data f p D) (hz : Centered f p) :
    (∫ z, pairInner f (diagonal p ∘ Prod.swap) (offDiagonal p) z ∂volume.prod volume) = 0 := by
  have he (w : Velocity) :
      (∫ v, pairInner f (diagonal p ∘ Prod.swap) (offDiagonal p) (v,w)) = 0 := by
    have hv := inner_mean_zero h.velocity_int hz.velocity (cross.flip (p w)) (cross w (p w))
    rw [← zero_mul (f w),← hv,← integral_mul_const]
    rfl
  rw [integral_prod_symm _ (h.pairInner_int h.diagonal_growth.swap h.offDiagonal_growth)]
  simp_rw [he,integral_zero]

private theorem lower_bound (h : Data f p D) (z : Velocity × Velocity) :
    pairSquare f (offDiagonal p) z +
      2 * pairInner f (offDiagonal p ∘ Prod.swap) (offDiagonal p) z -
      2 * pairInner f (diagonal p) (offDiagonal p) z -
      2 * pairInner f (diagonal p ∘ Prod.swap) (offDiagonal p) z ≤ pairSquare f (difference p) z := by
  have hn := sq_nonneg ‖difference p z + offDiagonal p z‖
  rw [norm_add_sq_real,difference_eq,inner_sub_left,inner_sub_left,inner_sub_left,
    real_inner_self_eq_norm_sq] at hn
  simp only [pairInner,pairSquare,Function.comp_apply,difference_eq]
  linarith only [mul_nonneg (mul_nonneg hn (h.pos z.1).le) (h.pos z.2).le]

/-- The diagonal terms vanish and the mixed contribution is nonnegative. -/
theorem integrated_lower_bound (h : Data f p D) (hz : Centered f p) :
    (∫ z, pairSquare f (offDiagonal p) z ∂volume.prod volume) ≤
      ∫ z, pairSquare f (difference p) z ∂volume.prod volume := by
  have hi := h.pairSquare_int h.offDiagonal_growth
  have hj := (h.pairInner_int h.offDiagonal_growth.swap h.offDiagonal_growth).const_mul 2
  have hk := (h.pairInner_int h.diagonal_growth h.offDiagonal_growth).const_mul 2
  have hl := (h.pairInner_int h.diagonal_growth.swap h.offDiagonal_growth).const_mul 2
  have he := integral_mono (((hi.add hj).sub hk).sub hl) h.difference_int (lower_bound h)
  rw [integral_sub' ((hi.add hj).sub hk) hl,integral_sub' (hi.add hj) hk,integral_add' hi hj,
    integral_const_mul,integral_const_mul,integral_const_mul,first_zero h hz,second_zero h hz,
    mul_zero,sub_zero,sub_zero] at he
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (mixed_nonneg h hz))) he

/-- The unweighted coercive inequality for any centered score with
linear growth and a density satisfying a covariance gap. -/
theorem coercivity (h : Data f p D) (hz : Centered f p) {c : ℝ}
    (hg : ∀ x, c * ‖x‖ ^ 2 ≤ ∫ v, ‖cross v x‖ ^ 2 * f v) :
    c * (∫ v, ‖p v‖ ^ 2 * f v) ≤ ∫ z, pairSquare f (difference p) z ∂volume.prod volume := by
  refine le_trans ?_ (integrated_lower_bound h hz)
  have hi := h.pairSquare_int h.offDiagonal_growth
  rw [integral_prod_symm _ hi,← integral_const_mul]
  apply integral_mono (h.fisher_int.const_mul c) hi.integral_prod_right
  intro w
  change c * (‖p w‖ ^ 2 * f w) ≤ ∫ v, ‖cross v (p w)‖ ^ 2 * f v * f w
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg (p w)) (h.pos _).le

end FengWangKac.Continuum
