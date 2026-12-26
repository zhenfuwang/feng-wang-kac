import FengWangKac.MomentDifferential

/-!
# Bernstein identities after subtracting the initial affine expansion

The frozen affine function has zero second derivative. The residual
therefore has the original reaction term, while the coefficient
derivative is contracted with the residual gradient.
-/

noncomputable section
open Real Set InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialBernstein
open Bernstein

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}

def residual (u : ℝ → Velocity → ℝ) (x : Velocity) (t : ℝ) (v : Velocity) :=
  u t v - (u 0 x + ⟪gradient (u 0) x,v-x⟫_ℝ)

theorem residual_smooth (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (x : Velocity) :
    ContDiffOn ℝ ∞ (Function.uncurry (residual u x)) (Ioi 0 ×ˢ univ) :=
  hs.sub (contDiffOn_const.add
    (contDiffOn_const.inner ℝ (contDiff_snd.contDiffOn.sub contDiffOn_const)))

theorem residual_continuous (h : IsClassicalLandauSolution u σ) (x : Velocity) :
    ContinuousOn (Function.uncurry (residual u x)) (Ici 0 ×ˢ univ) :=
  h.continuous.sub (continuousOn_const.add
    (continuousOn_const.inner (𝕜 := ℝ) (continuous_snd.continuousOn.sub continuousOn_const)))

theorem residual_gradient (hd : Differentiable ℝ (u t)) (x : Velocity) :
    gradient (residual u x t) = fun v => gradient (u t) v - gradient (u 0) x := by
  funext v
  have he : HasFDerivAt (fun y => u 0 x + ⟪gradient (u 0) x,y-x⟫_ℝ)
      (toDual ℝ Velocity (gradient (u 0) x)) v := by
    have hd' := ((innerSL ℝ (gradient (u 0) x)).hasFDerivAt.comp v
      ((hasFDerivAt_id v).sub_const x)).const_add (u 0 x)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, innerSL_apply] using hd'
  change (toDual ℝ Velocity).symm (fderiv ℝ (residual u x t) v) = _
  have hf : HasFDerivAt (residual u x t) _ v := (hd v).hasFDerivAt.sub he
  rw [hf.fderiv,map_sub,LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem residual_equation (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (x v : Velocity) :
    deriv (fun s => residual u x s v) t =
      frameLaplacian (σ t v) (residual u x t) v + 8 * π * u t v ^ 2 := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have hg : ContDiff ℝ ∞ (residual u x t) := smooth_space (residual_smooth hs x) ht
  have he : deriv (fun s => residual u x s v) t = deriv (fun s => u s v) t :=
    deriv_sub_const _
  rw [he, h.equation t ht, laplacian_hessian hf, laplacian_hessian hg,
    residual_gradient (hf.differentiable (by simp)), fderiv_sub_const]

theorem residual_square_equation (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (x v : Velocity) :
    scoreOperator (σ t v) 0 (fun s y => residual u x s y * residual u x s y) t v =
      16 * π * u t v ^ 2 * residual u x t v -
        2 * frameQuadratic (σ t v) (gradient (residual u x t) v) := by
  have hf : ContDiff ℝ ∞ (residual u x t) := smooth_space (residual_smooth hs x) ht
  have hc : ContDiff ℝ (1+1) (residual u x t) :=
    hf.of_le (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))
  have hd : DifferentiableAt ℝ (fun s => residual u x s v) t := (h.time t ht v).sub_const _
  rw [scoreOperator_mul (f := residual u x) (g := residual u x) hc hc hd hd,frameBilinear_self,
    scoreOperator,show frameBilinear (σ t v) 0 _ = 0 by simp [frameBilinear],
    residual_equation h hs ht]
  ring

theorem residual_gradient_equation (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (hd : ∀ p, Differentiable ℝ (fun x => landauQuadratic (u t) x p)) (x v : Velocity) :
    let p := gradient (residual u x t) v
    let H := fderiv ℝ (gradient (residual u x t)) v
    scoreOperator (σ t v) 0 (fun s => gradientSquare (residual u x s)) t v =
      -2 * (∑ i, ‖H (σ t v i)‖ ^ 2) +
      2 * fderiv ℝ (fun y => frameHessian (σ t y) H) v p +
      32 * π * u t v * ⟪gradient (u t) v,p⟫_ℝ := by
  let g := residual u x
  let a := fun y z => frameLaplacian (σ t y) (g t) z
  let p := gradient (g t) v
  have hf : ContDiff ℝ ∞ (g t) := smooth_space (residual_smooth hs x) ht
  have ha : Differentiable ℝ (Function.uncurry a) := by
    have hσ (q) : Differentiable ℝ (fun y => frameQuadratic (σ t y) q) := by
      simp_rw [h.factor t ht]
      exact hd q
    simp only [a,laplacian_hessian hf]
    exact frame_hessian_diff hσ _ (((smooth_gradient hf).fderiv_right
      (m := ∞) (by simp)).differentiable (by simp))
  have h₁ := D_diagonal (g := a) (ha (v,v)) p
  have h₂ : Differentiable ℝ (fun y => a y y) :=
    ha.comp (differentiable_id.prodMk differentiable_id)
  have h₃ : (fun y => a y v) =
      (fun y => frameHessian (σ t y) (fderiv ℝ (gradient (g t)) v)) :=
    funext fun _ => laplacian_hessian hf _ _
  rw [h₃] at h₁
  have ht' : deriv (fun s => gradientSquare (residual u x s) v) t =
      2 * D p (fun y => deriv (fun s => residual u x s y) t) v :=
    time_squared_gradient (residual_smooth hs x) ht v
  simp_rw [residual_equation h hs ht] at ht'
  have hd' := (h.space t ht).differentiable (by simp) v
  have h₄ : D p (fun y => a y y + 8 * π * u t y ^ 2) v =
      D p (fun y => a y y) v + 16 * π * u t v * ⟪gradient (u t) v,p⟫_ℝ := by
    have he : fderiv ℝ (u t) v p = ⟪gradient (u t) v,p⟫_ℝ :=
      (gradient_inner (u t) v p).symm
    have H := (h₂ v).hasFDerivAt.fun_add ((hd'.hasFDerivAt.pow 2).const_mul (8 * π))
    unfold D
    rw [H.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,he]
    norm_num
    ring
  dsimp only
  rw [scoreOperator,ht',h₄,h₁,show frameBilinear (σ t v) 0 _ = 0 by simp [frameBilinear]]
  unfold gradientSquare
  rw [bochner hf]
  unfold D a p g
  ring

end FengWangKac.InitialBernstein
