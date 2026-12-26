import FengWangKac.BernsteinMixed

/-!
# Squared-gradient identity with frozen diffusion

The third derivatives cancel by commuting directional derivatives. The
remaining nonnegative term is the sum of the squared norms of the
Hessian applied to the frame columns.
-/

noncomputable section
open Real Finset InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Bernstein

variable {f : Velocity → ℝ} {P : Velocity → Velocity}

theorem D_second (hf : ContDiff ℝ ∞ f) (x p w : Velocity) :
    D p (fun y => directionalSecond f y w) x =
      ⟪D w (D w (gradient f)) x,p⟫_ℝ := by
  have hd := smooth_gradient hf
  simp only [directionalSecond_D hf]
  rw [D_comm (smooth_D hf w).contDiffAt]
  have he : D p (D w f) = D w (D p f) := funext fun _ => D_comm hf.contDiffAt p w
  rw [he]
  have h1 : D p f = fun y => ⟪gradient f y,p⟫_ℝ := funext fun _ => (gradient_inner _ _ _).symm
  have h2 : D w (D p f) = fun y => ⟪D w (gradient f) y,p⟫_ℝ := by
    rw [h1]
    exact funext fun y => D_inner_const (hd.differentiable (by simp) y) w p
  rw [h2]
  exact D_inner_const ((smooth_D hd w).differentiable (by simp) x) w p

theorem second_norm_sq (hP : ContDiff ℝ ∞ P) (x w : Velocity) :
    directionalSecond (fun y => ‖P y‖ ^ 2) x w =
      2 * ‖D w P x‖ ^ 2 + 2 * ⟪D w (D w P) x,P x⟫_ℝ := by
  have hd := hP.differentiable (by simp)
  have hd' := (smooth_D hP w).differentiable (by simp)
  have he : D w (fun y => ‖P y‖ ^ 2) = fun y => 2 * ⟪D w P y, P y⟫_ℝ :=
    funext fun y => D_norm_sq (hd y) w
  rw [directionalSecond_D (hP.norm_sq ℝ), he]
  have h := (hd' x).inner ℝ (hd x)
  rw [D, fderiv_const_mul h, ContinuousLinearMap.smul_apply, smul_eq_mul,
    fderiv_inner_apply ℝ (hd' x) (hd x)]
  simp only [D, real_inner_self_eq_norm_sq, mul_add]

theorem bochner (hf : ContDiff ℝ ∞ f) (S : DiffusionFrame) (x : Velocity) :
    frameLaplacian S (fun y => ‖gradient f y‖ ^ 2) x =
      2 * (∑ i, ‖fderiv ℝ (gradient f) x (S i)‖ ^ 2) +
      2 * D (gradient f x) (fun y => frameLaplacian S f y) x := by
  have h (i : Fin 3) : DifferentiableAt ℝ (fun y => directionalSecond f y (S i)) x := by
    simp only [directionalSecond_D hf]
    exact (smooth_D (smooth_D hf _) _).differentiable (by simp) x
  simp only [frameLaplacian, second_norm_sq (smooth_gradient hf), D_sum h,
    D_second hf, mul_sum, sum_add_distrib]
  rfl

theorem squared_gradient (hf : ContDiff ℝ ∞ f) (x : Velocity) :
    gradient (fun y => ‖gradient f y‖ ^ 2) x =
      (2 : ℝ) • D (gradient f x) (gradient f) x := by
  apply ext_inner_right ℝ
  intro p
  rw [gradient_inner, D_norm_sq ((smooth_gradient hf).differentiable (by simp) x),
    real_inner_smul_left, hessian_symmetric hf]

theorem D_quadratic (hP : Differentiable ℝ P) (S : DiffusionFrame) (x p : Velocity) :
    D p (fun y => frameQuadratic S (P y)) x =
      2 * frameBilinear S (P x) (D p P x) := by
  have hi (i : Fin 3) : DifferentiableAt ℝ (fun y => ⟪P y,S i⟫_ℝ) x :=
    (hP x).inner ℝ (differentiableAt_const _)
  unfold frameQuadratic frameBilinear
  rw [D_sum (g := fun i y => ⟪P y,S i⟫_ℝ ^ 2) (fun i => (hi i).pow 2), mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← D_inner_const (hP x)]
  simp only [D, sq, fderiv_fun_mul (hi i) (hi i), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

end FengWangKac.Bernstein
