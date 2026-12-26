import FengWangKac.BernsteinProduct

/-!
# Radial profiles in the Bernstein estimate

The smooth argument is a multiple of the squared norm, including at the
origin. The first derivative is radial, and the second derivative splits
into a radial term and a trace term. All frame columns are frozen when
taking derivatives.
-/

noncomputable section

open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac

/-- Radially rescaled profile with inverse squared length scale a. -/
def radialProfile (η : ℝ → ℝ) (a : ℝ) (v : Velocity) := η (a * ‖v‖ ^ 2)

variable {η : ℝ → ℝ} {a : ℝ}

theorem radialProfile_smooth {n : WithTop ℕ∞} (hη : ContDiff ℝ n η) (a : ℝ) :
    ContDiff ℝ n (radialProfile η a) :=
  hη.comp (contDiff_const.mul (contDiff_norm_sq ℝ))

private theorem line_deriv (hη : Differentiable ℝ η) (a : ℝ) (v w : Velocity) (r : ℝ) :
    HasDerivAt (fun s : ℝ => radialProfile η a (v + s • w))
      (deriv η (a * ‖v + r • w‖ ^ 2) * (2 * a * (⟪v,w⟫_ℝ + r * ‖w‖ ^ 2))) r := by
  have h := (velocity_line_deriv v w r).norm_sq.const_mul a
  convert (hη (a * ‖v + r • w‖ ^ 2)).hasDerivAt.comp r h using 1
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

theorem directionalSecond_radialProfile (hη : ContDiff ℝ (1 + 1) η) (a : ℝ)
    (v w : Velocity) :
    directionalSecond (radialProfile η a) v w =
      deriv (deriv η) (a * ‖v‖ ^ 2) * (2 * a) ^ 2 * ⟪v,w⟫_ℝ ^ 2 +
      deriv η (a * ‖v‖ ^ 2) * (2 * a) * ‖w‖ ^ 2 := by
  have h := (line_deriv (hη.deriv'.differentiable le_rfl) a v w 0).mul
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add ⟪v,w⟫_ℝ).const_mul (2 * a))
  unfold directionalSecond
  rw [funext fun r => (line_deriv (hη.differentiable (by simp)) a v w r).deriv]
  refine h.deriv.trans ?_
  simp only [radialProfile,zero_smul,add_zero,zero_mul]
  ring

theorem frameLaplacian_radialProfile (hη : ContDiff ℝ (1 + 1) η) (a : ℝ)
    (σ : DiffusionFrame) (v : Velocity) :
    frameLaplacian σ (radialProfile η a) v =
      deriv (deriv η) (a * ‖v‖ ^ 2) * (2 * a) ^ 2 * frameQuadratic σ v +
      deriv η (a * ‖v‖ ^ 2) * (2 * a) * frameTrace σ := by
  simp only [frameLaplacian,directionalSecond_radialProfile hη,frameQuadratic,frameTrace,
    sum_add_distrib,mul_sum]

theorem frameQuadratic_gradient_radialProfile (hη : ContDiff ℝ (1 + 1) η) (a : ℝ)
    (σ : DiffusionFrame) (v : Velocity) :
    frameQuadratic σ (gradient (radialProfile η a) v) =
      (deriv η (a * ‖v‖ ^ 2) * (2 * a)) ^ 2 * frameQuadratic σ v := by
  have hd := (radialProfile_smooth hη a).differentiable (by simp) v
  rw [frameQuadratic, frameQuadratic, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← velocity_deriv_zero hd, (line_deriv (hη.differentiable (by simp)) a v (σ k) 0).deriv]
  simp only [zero_smul,add_zero,zero_mul]
  ring

/-- Squaring the profile factors out the cutoff from the quadratic form,
so the inverse cutoff in the maximum principle incurs no singularity. -/
theorem frameQuadratic_gradient_radialProfile_sq (hη : ContDiff ℝ (1 + 1) η) (a : ℝ)
    (σ : DiffusionFrame) (v : Velocity) :
    frameQuadratic σ (gradient (radialProfile (fun x => η x ^ 2) a) v) =
      radialProfile (fun x => η x ^ 2) a v *
        ((4 * a * deriv η (a * ‖v‖ ^ 2)) ^ 2 * frameQuadratic σ v) := by
  rw [frameQuadratic_gradient_radialProfile (hη.pow 2)]
  rw [((hη.differentiable (by simp) (a * ‖v‖ ^ 2)).hasDerivAt.fun_pow 2).deriv]
  unfold radialProfile
  norm_num
  ring

end FengWangKac
