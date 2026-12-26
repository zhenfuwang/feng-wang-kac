import FengWangKac.SharpSmoothDerivatives
import FengWangKac.SpatialProfile

/-!
# Uniform bounds for the score and logarithmic Hessian

Average the derivatives of the density, with Gaussian mass as a local
weight. Dividing by the new density then costs no scale-dependent
constant. Both bounds hold all the way to the initial time.
-/

noncomputable section
open MeasureTheory Real Filter Set InnerProductSpace
open scoped Topology ContDiff

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {l L h G H : ℝ}

theorem smooth_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : Continuous f) {g : Velocity → E} (v : Velocity) (C : ℝ)
    (hb : ∀ y : Velocity, ‖y‖ ≤ 1 → ‖g (v - h • y)‖ ≤ f (v - h • y) * C) :
    ‖smooth h g v‖ ≤ smooth h f v * C := by
  unfold smooth
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((smooth_integrable hc h v).mul_const _) ?_
  filter_upwards with y
  by_cases hy : kernel y = 0
  · simp [hy]
  rw [norm_smul,Real.norm_of_nonneg (kernel_nonneg _),smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb y (kernel_support y (subset_tsupport _ hy))) (kernel_nonneg _)

theorem smooth_gradient_le (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    ‖gradient (smooth h f) v‖ ≤ smooth h f v * (2 * G * bracket v) := by
  rw [gradient_smooth (density_contDiff hd hp hb) hh]
  refine smooth_norm_le hd.continuous _ _ fun y hy => (density_gradient hd hp hb _).trans ?_
  rw [mul_comm 2 G,mul_assoc G]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bracket_shift hh hh' v y hy)
    hb.gradient_nonneg) (hp _).le

theorem smooth_hessian_le (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    ‖fderiv ℝ (gradient (smooth h f)) v‖ ≤ smooth h f v * (4 * (H + G^2) * bracket v^2) := by
  rw [smooth_hessian hd hp hb hh hh']
  refine smooth_norm_le hd.continuous _ _ fun y hy => (density_hessian hd hp hb _).trans ?_
  have he := pow_le_pow_left₀ (bracket_pos _).le (bracket_shift hh hh' v y hy) 2
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he
    (add_nonneg hb.hessian_nonneg (sq_nonneg G))).trans_eq ?_) (hp _).le
  ring

theorem flux_of_density_bounds (hp : ∀ v, 0 < f v) (hc : ContDiff ℝ (1 + 1) f)
    (hG : 0 ≤ G) (hH : 0 ≤ H)
    (h₁ : ∀ v, ‖gradient f v‖ ≤ f v * (G * bracket v))
    (h₂ : ∀ v, ‖fderiv ℝ (gradient f) v‖ ≤ f v * (H * bracket v ^ 2)) :
    FluxBounds f G (H + G^2) := by
  have hd := hc.differentiable (by simp)
  have hs := (contDiff_logGradient hp hc).differentiable le_rfl
  have he : gradient f = f • logGradient f :=
    funext (gradient_eq_density_smul_logGradient hd hp)
  have hg (v : Velocity) : ‖logGradient f v‖ ≤ G * bracket v := by
    have h := h₁ v
    rw [gradient_eq_density_smul_logGradient hd hp,norm_smul,
      Real.norm_of_nonneg (hp v).le] at h
    exact le_of_mul_le_mul_left h (hp v)
  refine ⟨hG,by positivity,hs,hg,fun v => ?_⟩
  have hdf : ‖fderiv ℝ f v‖ ≤ f v * (G * bracket v) := by
    have he' : ‖gradient f v‖ = ‖fderiv ℝ f v‖ := (toDual ℝ Velocity).symm.norm_map _
    rw [← he']
    exact h₁ v
  have h := h₂ v
  rw [he,fderiv_smul (hd v) (hs v)] at h
  apply le_of_mul_le_mul_left _ (hp v)
  rw [logHessian]
  have he' : f v * ‖fderiv ℝ (logGradient f) v‖ = ‖f v • fderiv ℝ (logGradient f) v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (hp v).le]
  rw [he']
  refine (le_trans (b := ‖f v • fderiv ℝ (logGradient f) v +
      (fderiv ℝ f v).smulRight (logGradient f v)‖ +
      ‖(fderiv ℝ f v).smulRight (logGradient f v)‖) ?_ ?_)
  · simpa only [add_sub_cancel_left] using norm_le_norm_add_norm_sub
      (f v • fderiv ℝ (logGradient f) v + (fderiv ℝ f v).smulRight (logGradient f v))
      (f v • fderiv ℝ (logGradient f) v)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  refine (add_le_add h (mul_le_mul hdf (hg v) (norm_nonneg _) ((norm_nonneg _).trans hdf))).trans_eq ?_
  ring

theorem smooth_flux (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hd : Differentiable ℝ f) (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) :
    FluxBounds (smooth h f) (2 * G) (4 * (H + G^2) + (2 * G)^2) := by
  have hG := hb.gradient_nonneg
  have hH := hb.hessian_nonneg
  exact flux_of_density_bounds (smooth_profile hl hL hf hd.continuous hh hh').pos
    ((smooth_contDiff hd.continuous hh).of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))) (by positivity) (by positivity)
    (smooth_gradient_le hd hf.pos hb hh hh') (smooth_hessian_le hd hf.pos hb hh hh')

end FengWangKac.Sharp
