import FengWangKac.InitialBernsteinIdentity
import FengWangKac.MomentTrace

/-!
# Uniform affine approximation of the initial density

The initial Gaussian absorbs the quadratic growth allowed for the
logarithmic derivatives. This gives a global Hessian bound, even when
the initial second derivatives are discontinuous.
-/

noncomputable section
open Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.InitialBernstein

variable {a : InitialBounds} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
  {σ : ℝ → Velocity → DiffusionFrame} {K : ℝ}

def size (a : InitialBounds) := a.L₀ * (1+a.L₀)

def slopeBound (a : InitialBounds) := size a * a.L₁

def curvatureBound (a : InitialBounds) := size a * (a.L₂ + a.L₁^2)

theorem size_pos (a : InitialBounds) : 0 < size a := by
  have := a.gaussian_pos
  unfold size
  positivity

theorem slopeBound_pos (a : InitialBounds) : 0 < slopeBound a :=
  mul_pos (size_pos a) a.gradient_pos

theorem curvatureBound_pos (a : InitialBounds) : 0 < curvatureBound a :=
  mul_pos (size_pos a) (add_pos_of_pos_of_nonneg a.hessian_pos (sq_nonneg _))

theorem size_bound (hi : InitialDensity a f) (v : Velocity) :
    ‖f v‖ * bracket v ^ 2 ≤ size a := by
  have hL := a.gaussian_pos
  rw [Real.norm_of_nonneg (hi.nonneg _)]
  refine (mul_le_mul_of_nonneg_right (hi.gaussian v) (sq_nonneg _)).trans ?_
  rw [neg_div,exp_neg, size, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  rw [inv_mul_le_iff₀ (exp_pos _), bracket_sq]
  have he := add_one_le_exp (‖v‖ ^ 2 / a.L₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
  field_simp
  nlinarith [sq_nonneg ‖v‖]

theorem slope_bound (hi : InitialDensity a f) (v : Velocity) :
    ‖gradient f v‖ ≤ slopeBound a := by
  rw [gradient_eq_density_smul_logGradient hi.differentiable hi.pos,norm_smul]
  have hv := bracket_pos v
  have h₁ := a.gradient_pos
  have hx : bracket v ≤ bracket v^2 := by nlinarith [bracket_ge_one v]
  calc
    _ ≤ ‖f v‖ * (a.L₁ * bracket v) :=
      mul_le_mul_of_nonneg_left (hi.gradient_bound v) (norm_nonneg _)
    _ = ‖f v‖ * bracket v * a.L₁ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (size_bound hi v)) h₁.le

theorem initial_gradient_diff (hi : InitialDensity a f) : Differentiable ℝ (gradient f) := by
  have he : gradient f = f • logGradient f :=
    funext (gradient_eq_density_smul_logGradient hi.differentiable hi.pos)
  rw [he]
  exact hi.differentiable.smul hi.gradient_diff

theorem curvature_bound (hi : InitialDensity a f) (v : Velocity) :
    ‖fderiv ℝ (gradient f) v‖ ≤ curvatureBound a := by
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
    _ = ‖f v‖ * bracket v^2 * (a.L₂ + a.L₁^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (size_bound hi v)
      (add_nonneg a.hessian_pos.le (sq_nonneg _))

theorem residual_initial (hi : InitialDensity a (u 0)) (x v : Velocity) :
    |residual u x 0 v| ≤ curvatureBound a * ‖v-x‖^2 := by
  let γ := fun r : ℝ => x + r • (v-x)
  let g := fun r : ℝ => u 0 (γ r)
  have hder (r : ℝ) : HasDerivAt g ⟪gradient (u 0) (γ r),v-x⟫_ℝ r := by
    have hline : HasDerivAt γ (v-x) r := by
      simpa [γ] using ((hasDerivAt_id' r).smul_const (v-x)).const_add x
    rw [gradient,toDual_symm_apply]
    exact (hi.differentiable _).hasFDerivAt.comp_hasDerivAt r hline
  have hdiff : Differentiable ℝ g := fun r => (hder r).differentiableAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope g zero_lt_one hdiff.continuous.continuousOn
    hdiff.differentiableOn
  rw [(hder r).deriv] at he
  have h₀ : γ 0 = x := by simp [γ]
  have h₁ : γ 1 = v := by simp [γ]
  simp only [g,h₀,h₁,sub_zero,div_one] at he
  have hm := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => initial_gradient_diff hi y) (fun y _ => curvature_bound hi y)
    (x := x) (y := γ r) (mem_univ _) (mem_univ _)
  have hγ : ‖γ r - x‖ ≤ ‖v-x‖ := by
    rw [show γ r = x + r • (v-x) from rfl,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le
  rw [residual,← sub_sub,← he,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [sq ‖v-x‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hm.trans (mul_le_mul_of_nonneg_left hγ (curvatureBound_pos _).le)) (norm_nonneg _)

theorem residual_linear (hi : InitialDensity a (u 0)) (h : IsClassicalLandauSolution u σ)
    {t : ℝ} (ht : 0 ≤ t) (hu : ∀ v, u t v ≤ K) (x v : Velocity) :
    |residual u x t v| ≤ K + a.L₀ + slopeBound a * ‖v-x‖ := by
  rw [residual,← sub_sub]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_)
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (slope_bound hi x) (norm_nonneg _))))
  rw [abs_of_nonneg (h.nonneg t ht v), ← Real.norm_eq_abs]
  exact add_le_add (hu v) (hi.bounded x)

end FengWangKac.InitialBernstein
