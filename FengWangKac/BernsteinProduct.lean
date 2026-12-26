import FengWangKac.BernsteinBasic

/-!
# Product rules for the Bernstein operator

All directions in the frame are held fixed at the evaluation point.
The same product rule will be used for the auxiliary quotient in
Lemma 2.3 and the localized maximum principle.
-/

noncomputable section
open Real Finset InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {f g : Velocity → ℝ} {v : Velocity}

theorem velocity_line_deriv (v w : Velocity) (r : ℝ) :
    HasDerivAt (fun s : ℝ => v + s • w) w r := by
  simpa using ((hasDerivAt_id' r).smul_const w).const_add v

theorem velocity_deriv_zero (hf : DifferentiableAt ℝ f v) (w : Velocity) :
    deriv (fun r : ℝ => f (v + r • w)) 0 = ⟪gradient f v,w⟫_ℝ := by
  have hx : DifferentiableAt ℝ f (v + (0 : ℝ) • w) := by simpa
  simpa only [gradient, toDual_symm_apply, Function.comp_def, zero_smul, add_zero] using
    (hx.hasFDerivAt.comp_hasDerivAt 0 (velocity_line_deriv v w 0)).deriv

private theorem second_mul {u z : ℝ → ℝ}
    (hu : ContDiff ℝ (1 + 1) u) (hz : ContDiff ℝ (1 + 1) z) :
    deriv (deriv (fun s => u s * z s)) 0 =
      u 0 * deriv (deriv z) 0 + z 0 * deriv (deriv u) 0 + 2 * (deriv u 0 * deriv z 0) := by
  have du := hu.differentiable (by simp)
  have dz := hz.differentiable (by simp)
  have du' := hu.deriv'.differentiable le_rfl 0
  have dz' := hz.deriv'.differentiable le_rfl 0
  have he : deriv (fun s => u s * z s) = deriv u * z + u * deriv z :=
    funext fun s => deriv_fun_mul (du s) (dz s)
  rw [he, deriv_add (du'.mul (dz 0)) ((du 0).mul dz'),
    deriv_mul du' (dz 0), deriv_mul (du 0) dz']
  ring

theorem directionalSecond_mul (hf : ContDiff ℝ (1 + 1) f) (hg : ContDiff ℝ (1 + 1) g)
    (v w : Velocity) :
    directionalSecond (fun x => f x * g x) v w =
      f v * directionalSecond g v w + g v * directionalSecond f v w +
        2 * (⟪gradient f v,w⟫_ℝ * ⟪gradient g v,w⟫_ℝ) := by
  have h : ContDiff ℝ (1 + 1) (fun r : ℝ => v + r • w) := by fun_prop
  have hm := second_mul (hf.comp h) (hg.comp h)
  simp only [Function.comp_def, zero_smul, add_zero] at hm
  rw [velocity_deriv_zero (hf.differentiable (by simp) v),
    velocity_deriv_zero (hg.differentiable (by simp) v)] at hm
  exact hm

theorem frameLaplacian_mul (hf : ContDiff ℝ (1 + 1) f) (hg : ContDiff ℝ (1 + 1) g)
    (σ : DiffusionFrame) (v : Velocity) :
    frameLaplacian σ (fun x => f x * g x) v =
      f v * frameLaplacian σ g v + g v * frameLaplacian σ f v +
        2 * frameBilinear σ (gradient f v) (gradient g v) := by
  simp only [frameLaplacian, directionalSecond_mul hf hg, frameBilinear, sum_add_distrib, mul_sum]

theorem velocity_gradient_mul (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    gradient (fun x => f x * g x) v = f v • gradient g v + g v • gradient f v := by
  simp only [gradient, fderiv_fun_mul hf hg, map_add, map_smulₛₗ, starRingEnd_apply, star_trivial]

theorem frameBilinear_gradient_mul (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v)
    (σ : DiffusionFrame) (p : Velocity) :
    frameBilinear σ p (gradient (fun x => f x * g x) v) =
      f v * frameBilinear σ p (gradient g v) + g v * frameBilinear σ p (gradient f v) := by
  rw [velocity_gradient_mul hf hg]
  simp only [frameBilinear, inner_add_left, real_inner_smul_left, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- The product rule applies to space-time cutoffs and to static cutoffs. -/
theorem bernsteinOperator_mul {u z : ℝ → Velocity → ℝ} {t : ℝ}
    (hu : ContDiff ℝ (1 + 1) (u t)) (hz : ContDiff ℝ (1 + 1) (z t))
    (du : DifferentiableAt ℝ (fun s => u s v) t) (dz : DifferentiableAt ℝ (fun s => z s v) t)
    (σ : DiffusionFrame) (p : Velocity) (Y : ℝ) :
    bernsteinOperator σ p Y (fun t x => u t x * z t x) t v =
      u t v * bernsteinOperator σ p Y z t v + z t v * bernsteinOperator σ p Y u t v -
        2 * frameBilinear σ (gradient (u t) v) (gradient (z t) v) := by
  unfold bernsteinOperator
  rw [deriv_fun_mul du dz, frameLaplacian_mul hu hz,
    frameBilinear_gradient_mul (hu.differentiable (by simp) v) (hz.differentiable (by simp) v)]
  ring

end FengWangKac
