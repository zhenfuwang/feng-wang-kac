import FengWangKac.BernsteinBochner
import FengWangKac.BernsteinFrame
import FengWangKac.BernsteinQuotient

/-!
# Spatial differentiation of the logarithmic equation

For each of the two contractions, differentiate the coefficient and
the function separately. The third derivatives and the drift in the
squared-gradient equation then cancel exactly.
-/

noncomputable section
open Real Finset InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Bernstein

variable {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame}

private theorem D_pair {g h : Velocity → ℝ} (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (v p : Velocity) :
    D p (fun x => g x + h x) v = D p g v + D p h v := by
  rw [D, fderiv_fun_add (hg v) (hh v), ContinuousLinearMap.add_apply]
  rfl

private theorem D_reaction (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (v : Velocity) :
    D (logGradient f v) (fun x => 8 * π * f x) v = 8 * π * f v * ‖logGradient f v‖ ^ 2 := by
  have hd := hf.differentiable (by simp) v
  have he : fderiv ℝ f v = f v • fderiv ℝ (logDensity f) v := by
    unfold logDensity
    rw [fderiv.log hd (hp v).ne', smul_smul, mul_inv_cancel₀ (hp v).ne', one_smul]
  rw [D, fderiv_const_mul hd, ContinuousLinearMap.smul_apply, smul_eq_mul, he,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hx : (fderiv ℝ (logDensity f) v) (logGradient f v) = ‖logGradient f v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (gradient_inner (logDensity f) v (logGradient f v)).symm
  rw [hx]
  ring

private theorem D_diagonal_diff {g : Velocity → Velocity → ℝ}
    (hg : Differentiable ℝ (Function.uncurry g)) : Differentiable ℝ (fun x => g x x) :=
  hg.comp (differentiable_id.prodMk differentiable_id)

theorem spatial_equation (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (hd : ∀ p, Differentiable ℝ (fun x => frameQuadratic (σ x) p)) (v : Velocity) :
    let p := logGradient f v
    let H := logHessian f v
    2 * D p (fun x => frameLaplacian (σ x) (logDensity f) x +
      frameQuadratic (σ x) (logGradient f x) + 8 * π * f x) v -
      frameLaplacian (σ v) (bernsteinX f) v -
      2 * frameBilinear (σ v) p (gradient (bernsteinX f) v) =
      -2 * (∑ i, ‖H (σ v i)‖ ^ 2) +
      2 * D p (fun x => frameHessian (σ x) H) v +
      2 * D p (fun x => frameQuadratic (σ x) p) v +
      16 * π * f v * ‖p‖ ^ 2 := by
  have hg : ContDiff ℝ ∞ (logDensity f) := hf.log fun x => (hp x).ne'
  have hs : ContDiff ℝ ∞ (logGradient f) := smooth_gradient hg
  have hH : Differentiable ℝ (logHessian f) :=
    (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hP := hs.differentiable (by simp)
  let a (x y : Velocity) := frameLaplacian (σ x) (logDensity f) y
  let b (x y : Velocity) := frameQuadratic (σ x) (logGradient f y)
  have ha : Differentiable ℝ (Function.uncurry a) := by
    simp only [a, laplacian_hessian hg]
    exact frame_hessian_diff hd _ hH
  have hb : Differentiable ℝ (Function.uncurry b) := frame_quadratic_diff hd _ hP
  have hr : Differentiable ℝ (fun x => 8 * π * f x) :=
    (hf.differentiable (by simp)).const_mul _
  have hab : Differentiable ℝ (fun x => a x x + b x x) :=
    (D_diagonal_diff ha).add (D_diagonal_diff hb)
  have he := D_pair hab hr v (logGradient f v)
  have he' := D_pair (D_diagonal_diff ha) (D_diagonal_diff hb) v (logGradient f v)
  have h₁ := D_diagonal (ha (v,v)) (logGradient f v)
  have h₂ := D_diagonal (hb (v,v)) (logGradient f v)
  simp only [a, b] at he he' h₁ h₂
  have hfr : (fun x => frameLaplacian (σ x) (logDensity f) v) =
      fun x => frameHessian (σ x) (logHessian f v) := funext fun _ => laplacian_hessian hg _ _
  rw [hfr] at h₁
  have h₃ : frameLaplacian (σ v) (bernsteinX f) v =
      2 * (∑ i, ‖logHessian f v (σ v i)‖ ^ 2) +
      2 * D (logGradient f v) (fun y => frameLaplacian (σ v) (logDensity f) y) v :=
    bochner hg (σ v) v
  have h₄ : gradient (bernsteinX f) v = (2 : ℝ) • D (logGradient f v) (logGradient f) v :=
    squared_gradient hg v
  have h₅ (p q : Velocity) : frameBilinear (σ v) p ((2 : ℝ) • q) =
      2 * frameBilinear (σ v) p q := by
    simp only [frameBilinear, real_inner_smul_left, mul_sum, mul_left_comm (2 : ℝ)]
  dsimp only
  rw [he, he', h₁, h₂, h₃, h₄, h₅, D_quadratic hP, D_reaction hf hp]
  unfold logHessian logGradient
  ring

end FengWangKac.Bernstein
