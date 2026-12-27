import FengWangKac.SharpInitialData
import FengWangKac.MomentTrace

/-!
# Weighted local gradient estimates for the initial density

The parabolic comparison arguments only need an affine expansion with
quadratic remainder. A Lipschitz bound on each ball suffices and also
covers data whose logarithmic Hessian is only defined almost everywhere.
-/

noncomputable section
open MeasureTheory Real Metric InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

structure InitialControl (a : InitialBounds) (f : Velocity → ℝ) : Prop
    extends Sharp.BasicData a.L₀ a.L₁ f where
  lip : ∀ (z : Velocity) (R B : ℝ),
    (∀ w ∈ closedBall z R, (a.L₂ + a.L₁^2) * bracket w^2 * f w ≤ B) →
    ∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
      ‖gradient f x - gradient f y‖ ≤ B * ‖x-y‖

variable {a : InitialBounds} {f : Velocity → ℝ}

namespace InitialControl

theorem nonneg (h : InitialControl a f) (v : Velocity) : 0 ≤ f v := (h.pos v).le

theorem differentiable (h : InitialControl a f) : Differentiable ℝ f := by
  simpa only [logDensity, exp_log (h.pos _)] using h.log_diff.exp

theorem bounded (h : InitialControl a f) (v : Velocity) : ‖f v‖ ≤ a.L₀ := by
  rw [Real.norm_of_nonneg (h.nonneg _)]
  exact (h.gaussian v).trans (mul_le_of_le_one_right a.gaussian_pos.le
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      a.gaussian_pos.le)))

theorem gaussian_lower (h : InitialControl a f) (v : Velocity) :
    exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁) * exp (-(2 * a.L₁) * ‖v‖ ^ 2) ≤ f v :=
  gaussian_lower_of_log_gradient a.gradient_pos.le h.pos h.mass h.energy h.log_diff h.gradient_bound v

end InitialControl

theorem InitialDensity.local_curvature (hi : InitialDensity a f) (v : Velocity) :
    ‖fderiv ℝ (gradient f) v‖ ≤ (a.L₂ + a.L₁^2) * bracket v^2 * f v := by
  have he : gradient f = f • logGradient f :=
    funext (gradient_eq_density_smul_logGradient hi.differentiable hi.pos)
  have hdf : ‖fderiv ℝ f v‖ ≤ ‖f v‖ * (a.L₁ * bracket v) := by
    have he' : ‖gradient f v‖ = ‖fderiv ℝ f v‖ := (toDual ℝ Velocity).symm.norm_map _
    rw [← he',gradient_eq_density_smul_logGradient hi.differentiable hi.pos,norm_smul]
    exact mul_le_mul_of_nonneg_left (hi.gradient_bound v) (norm_nonneg _)
  rw [he,fderiv_smul (hi.differentiable v) (hi.gradient_diff v)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
  calc
    _ ≤ ‖f v‖ * (a.L₂ * bracket v^2) + ‖f v‖ * (a.L₁ * bracket v) * (a.L₁ * bracket v) :=
      add_le_add (mul_le_mul_of_nonneg_left (hi.hessian_bound v) (norm_nonneg _))
        (mul_le_mul hdf (hi.gradient_bound v) (norm_nonneg _) ((norm_nonneg _).trans hdf))
    _ = _ := by rw [Real.norm_of_nonneg (hi.nonneg v)]; ring

theorem InitialDensity.control (hi : InitialDensity a f) : InitialControl a f := by
  refine ⟨⟨hi.pos,hi.mass,hi.momentum,hi.energy,hi.gaussian,hi.log_diff,hi.gradient_bound⟩,?_⟩
  intro z R B hb x hx y hy
  have he : gradient f = f • logGradient f :=
    funext (gradient_eq_density_smul_logGradient hi.differentiable hi.pos)
  have hd : Differentiable ℝ (gradient f) := he.symm ▸ hi.differentiable.smul hi.gradient_diff
  exact (convex_closedBall z R).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hd w)
    (fun w hw => (hi.local_curvature w).trans (hb w hw)) hy hx

end FengWangKac
