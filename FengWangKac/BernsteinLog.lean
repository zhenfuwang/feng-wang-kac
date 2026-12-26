import FengWangKac.BernsteinProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithmic Landau equation

Writing the density as the exponential of its logarithm gives the
quadratic score term. The equation for the denominator of the Bernstein
quotient follows by subtracting the logarithm from a constant.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {t : ℝ}

private theorem second_exp {g : ℝ → ℝ} (h : ContDiff ℝ (1 + 1) g) :
    deriv (deriv (fun s => exp (g s))) 0 =
      exp (g 0) * (deriv (deriv g) 0 + deriv g 0 ^ 2) := by
  have hd := h.differentiable (by simp)
  have hd' := h.deriv'.differentiable le_rfl 0
  have he : deriv (fun s => exp (g s)) = (fun s => exp (g s)) * deriv g :=
    funext fun s => (hd s).hasDerivAt.exp.deriv
  rw [he, deriv_mul (hd 0).exp hd', (hd 0).hasDerivAt.exp.deriv]
  ring

theorem directionalSecond_exp (hf : ContDiff ℝ (1 + 1) f) (v w : Velocity) :
    directionalSecond (fun x => exp (f x)) v w =
      exp (f v) * (directionalSecond f v w + ⟪gradient f v,w⟫_ℝ ^ 2) := by
  have h : ContDiff ℝ (1 + 1) (fun r : ℝ => v + r • w) := by fun_prop
  have he := second_exp (hf.comp h)
  simp only [Function.comp_def, zero_smul, add_zero] at he
  rw [velocity_deriv_zero (hf.differentiable (by simp) v)] at he
  exact he

theorem frameLaplacian_exp (hf : ContDiff ℝ (1 + 1) f) (S : DiffusionFrame) (v : Velocity) :
    frameLaplacian S (fun x => exp (f x)) v =
      exp (f v) * (frameLaplacian S f v + frameQuadratic S (gradient f v)) := by
  simp only [frameLaplacian, directionalSecond_exp hf, frameQuadratic, ← mul_sum, sum_add_distrib]

theorem frameLaplacian_log (hf : ContDiff ℝ (1 + 1) f) (hp : ∀ x, 0 < f x)
    (S : DiffusionFrame) (v : Velocity) :
    frameLaplacian S f v =
      f v * (frameLaplacian S (logDensity f) v + frameQuadratic S (logGradient f v)) := by
  have hd : ContDiff ℝ (1 + 1) (logDensity f) := hf.log fun x => (hp x).ne'
  have he (x : Velocity) : exp (logDensity f x) = f x := exp_log (hp x)
  simpa only [he] using frameLaplacian_exp hd S v

theorem IsClassicalLandauSolution.log_equation (h : IsClassicalLandauSolution u σ)
    (ht : 0 < t) (hp : ∀ x, 0 < u t x) (v : Velocity) :
    deriv (fun s => log (u s v)) t =
      frameLaplacian (σ t v) (logDensity (u t)) v +
        frameQuadratic (σ t v) (logGradient (u t) v) + 8 * π * u t v := by
  rw [((h.time t ht v).hasDerivAt.log (hp v).ne').deriv, h.equation t ht,
    frameLaplacian_log (h.space t ht) hp]
  have := (hp v).ne'
  field_simp

theorem gradient_bernsteinY (U : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    gradient (bernsteinY U f) v = -logGradient f v := by
  change gradient (fun w => U - logDensity f w) v = -gradient (logDensity f) v
  simp only [gradient, fderiv_const_sub, map_neg]

theorem frameLaplacian_bernsteinY (U : ℝ) (f : Velocity → ℝ) (S : DiffusionFrame)
    (v : Velocity) :
    frameLaplacian S (bernsteinY U f) v = -frameLaplacian S (logDensity f) v := by
  have he (g : ℝ → ℝ) : deriv (fun r => U - g r) = fun r => -deriv g r :=
    funext fun _ => deriv_const_sub U
  simp only [frameLaplacian, directionalSecond, bernsteinY, logDensity, he, deriv.fun_neg,
    sum_neg_distrib]

theorem frameBilinear_neg_right (S : DiffusionFrame) (p q : Velocity) :
    frameBilinear S p (-q) = -frameBilinear S p q := by
  simp only [frameBilinear, inner_neg_left, mul_neg, sum_neg_distrib]

/-- The drifted equation for the denominator. -/
theorem IsClassicalLandauSolution.bernsteinY_equation (h : IsClassicalLandauSolution u σ)
    (ht : 0 < t) (hp : ∀ x, 0 < u t x) (U : ℝ) (v : Velocity) :
    deriv (fun s => bernsteinY U (u s) v) t -
      frameLaplacian (σ t v) (bernsteinY U (u t)) v -
      2 * frameBilinear (σ t v) (logGradient (u t) v) (gradient (bernsteinY U (u t)) v) =
      frameQuadratic (σ t v) (logGradient (u t) v) - 8 * π * u t v := by
  rw [frameLaplacian_bernsteinY, gradient_bernsteinY, frameBilinear_neg_right,
    frameBilinear_self]
  simp only [bernsteinY, deriv_const_sub, h.log_equation ht hp]
  ring

end FengWangKac
