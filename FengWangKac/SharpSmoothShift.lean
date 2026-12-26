import FengWangKac.SharpSmoothDerivatives

/-!
# Local comparison for the density and its gradient

On a ball of radius h at most one, the logarithm oscillates by at
most twice the score constant times h times the Japanese bracket.
The same comparison gives a weighted quadratic Taylor remainder.
-/

noncomputable section
open MeasureTheory Real Filter Set InnerProductSpace Metric
open scoped Topology ContDiff InnerProductSpace

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {h G H : ℝ}

/-- The upper comparison factor for the density on the averaging ball. -/
def shiftFactor (G h : ℝ) (v : Velocity) := exp (2 * G * h * bracket v)

theorem shiftFactor_pos (G h : ℝ) (v : Velocity) : 0 < shiftFactor G h v := exp_pos _

theorem bracket_near {v w : Velocity} (hh' : h ≤ 1) (hw : w ∈ closedBall v h) :
    bracket w ≤ 2 * bracket v := by
  rw [mem_closedBall,dist_eq_norm] at hw
  rw [two_mul]
  exact (bracket_le_dist_add _ _).trans
    (add_le_add_right (hw.trans (hh'.trans (bracket_ge_one _))) _)

theorem density_near (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) {v w : Velocity}
    (hw : w ∈ closedBall v h) :
    f v / shiftFactor G h v ≤ f w ∧ f w ≤ f v * shiftFactor G h v := by
  have hg := hb.gradient_nonneg
  have hv := bracket_pos v
  have hl : Differentiable ℝ (logDensity f) := hd.log fun x => (hp x).ne'
  have hb' (x) (hx : x ∈ closedBall v h) : ‖fderiv ℝ (logDensity f) x‖ ≤ G * (2 * bracket v) := by
    have he : ‖logGradient f x‖ = ‖fderiv ℝ (logDensity f) x‖ := (toDual ℝ Velocity).symm.norm_map _
    rw [← he]
    exact (hb.gradient _).trans (mul_le_mul_of_nonneg_left (bracket_near hh' hx) hg)
  have hm := (convex_closedBall v h).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hl x) hb' (mem_closedBall_self hh.le) hw
  rw [mem_closedBall,dist_eq_norm] at hw
  have hs := hm.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [Real.norm_eq_abs,abs_le] at hs
  change -_ ≤ log (f w) - log (f v) ∧ log (f w) - log (f v) ≤ _ at hs
  have h₁ : log (f v) - 2*G*h*bracket v ≤ log (f w) := by linarith only [hs.1]
  have h₂ : log (f w) ≤ log (f v) + 2*G*h*bracket v := by linarith only [hs.2]
  simpa only [exp_sub,exp_add,exp_log (hp _),shiftFactor] using
    And.intro (exp_le_exp.mpr h₁) (exp_le_exp.mpr h₂)

def curvatureMajorant (f : Velocity → ℝ) (G H h : ℝ) (v : Velocity) :=
  f v * shiftFactor G h v * (4 * (H+G^2) * bracket v ^ 2)

theorem curvatureMajorant_nonneg (hp : ∀ v, 0 < f v) (hb : FluxBounds f G H) (h : ℝ)
    (v : Velocity) : 0 ≤ curvatureMajorant f G H h v := by
  have hH := hb.hessian_nonneg
  have hv := hp v
  have hs := shiftFactor_pos G h v
  unfold curvatureMajorant
  positivity

theorem gradient_near (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) {v w : Velocity}
    (hw : w ∈ closedBall v h) :
    ‖gradient f w - gradient f v‖ ≤ curvatureMajorant f G H h v * h := by
  have hH := hb.hessian_nonneg
  have hc (x) (hx : x ∈ closedBall v h) :
      ‖fderiv ℝ (gradient f) x‖ ≤ curvatureMajorant f G H h v := by
    refine (density_hessian hd hp hb _).trans (mul_le_mul
      (density_near hd hp hb hh hh' hx).2 ?_ (by positivity)
      (mul_nonneg (hp v).le (shiftFactor_pos _ _ _).le))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos _).le
      (bracket_near hh' hx) 2) (by positivity : 0 ≤ H + G^2)).trans_eq ?_
    ring
  have hm := (convex_closedBall v h).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => gradient_diff hd hp hb x) hc (mem_closedBall_self hh.le) hw
  rw [mem_closedBall,dist_eq_norm] at hw
  exact hm.trans (mul_le_mul_of_nonneg_left hw (curvatureMajorant_nonneg hp hb h v))

theorem density_taylor (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) {v w : Velocity}
    (hw : w ∈ closedBall v h) :
    |f w - f v - ⟪gradient f v,w-v⟫_ℝ| ≤ curvatureMajorant f G H h v * h ^ 2 := by
  let γ := fun r : ℝ => v + r • (w-v)
  let g := fun r : ℝ => f (γ r)
  have hder (r : ℝ) : HasDerivAt g ⟪gradient f (γ r),w-v⟫_ℝ r := by
    have hline : HasDerivAt γ (w-v) r := by
      simpa [γ] using ((hasDerivAt_id' r).smul_const (w-v)).const_add v
    rw [gradient,toDual_symm_apply]
    exact (hd _).hasFDerivAt.comp_hasDerivAt r hline
  have hdiff : Differentiable ℝ g := fun r => (hder r).differentiableAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope g zero_lt_one hdiff.continuous.continuousOn
    hdiff.differentiableOn
  rw [(hder r).deriv] at he
  have h₀ : γ 0 = v := by simp [γ]
  have h₁ : γ 1 = w := by simp [γ]
  simp only [g,h₀,h₁,sub_zero,div_one] at he
  rw [mem_closedBall,dist_eq_norm] at hw
  have hγ : γ r ∈ closedBall v h := by
    rw [mem_closedBall,dist_eq_norm,show γ r = v + r • (w-v) from rfl,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans hw
  rw [← he,← inner_sub_left,sq h,← mul_assoc]
  have hg := gradient_near hd hp hb hh hh' hγ
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hg hw (norm_nonneg _) ((norm_nonneg _).trans hg))

end FengWangKac.Sharp
