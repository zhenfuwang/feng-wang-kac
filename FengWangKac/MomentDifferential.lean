import FengWangKac.BernsteinIdentity

/-!
# Evolution of the absolute spatial gradient

We use the Bochner identity on the density before taking logarithms.
The resulting equation has no drift and only one derivative of the
convolved matrix.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac
open Bernstein

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}

def gradientSquare (f : Velocity → ℝ) (v : Velocity) := ‖gradient f v‖ ^ 2

theorem IsClassicalLandauSolution.gradientSquare_equation (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (hd : ∀ p, Differentiable ℝ (fun x => landauQuadratic (u t) x p)) (v : Velocity) :
    let p := gradient (u t) v
    let H := fderiv ℝ (gradient (u t)) v
    scoreOperator (σ t v) 0 (fun s => gradientSquare (u s)) t v =
      -2 * (∑ i, ‖H (σ t v i)‖ ^ 2) +
      2 * fderiv ℝ (fun x => frameHessian (σ t x) H) v p +
      32 * π * u t v * ‖p‖ ^ 2 := by
  let a := fun x y => frameLaplacian (σ t x) (u t) y
  let p := gradient (u t) v
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have ha : Differentiable ℝ (Function.uncurry a) := by
    have hσ (q) : Differentiable ℝ (fun x => frameQuadratic (σ t x) q) := by
      simp_rw [h.factor t ht]
      exact hd q
    simp only [a, laplacian_hessian hf]
    exact frame_hessian_diff hσ _ (((smooth_gradient hf).fderiv_right
      (m := ∞) (by simp)).differentiable (by simp))
  have h₁ := D_diagonal (g := a) (ha (v,v)) p
  have h₂ : Differentiable ℝ (fun x => a x x) :=
    ha.comp (differentiable_id.prodMk differentiable_id)
  have h₃ : (fun x => a x v) =
      (fun x => frameHessian (σ t x) (fderiv ℝ (gradient (u t)) v)) :=
    funext fun _ => laplacian_hessian hf _ _
  rw [h₃] at h₁
  have ht' : deriv (fun s => gradientSquare (u s) v) t =
      2 * D p (fun x => deriv (fun s => u s x) t) v := time_squared_gradient hs ht v
  simp_rw [h.equation t ht] at ht'
  have hd' := hf.differentiable (by simp) v
  have h₄ : D p (fun x => a x x + 8 * π * u t x ^ 2) v =
      D p (fun x => a x x) v + 16 * π * u t v * ‖p‖ ^ 2 := by
    have he : fderiv ℝ (u t) v p = ‖p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact (gradient_inner (u t) v p).symm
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
  unfold D a p
  ring

theorem IsClassicalLandauSolution.square_equation (h : IsClassicalLandauSolution u σ)
    (ht : 0 < t) (v : Velocity) :
    scoreOperator (σ t v) 0 (fun s x => u s x * u s x) t v =
      16 * π * u t v ^ 3 - 2 * frameQuadratic (σ t v) (gradient (u t) v) := by
  have hc := h.space t ht
  have hd := h.time t ht v
  rw [scoreOperator_mul hc hc hd hd, frameBilinear_self,scoreOperator,
    show frameBilinear (σ t v) 0 _ = 0 by simp [frameBilinear],h.equation t ht]
  ring

end FengWangKac
