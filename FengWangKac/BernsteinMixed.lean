import FengWangKac.BernsteinProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Commutation of directional derivatives

The identities below apply both in space and in space-time. In the
Bernstein calculation they allow differentiation along the frozen
value of the score, independently of the diffusion frame.
-/

noncomputable section
open Real Finset InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Bernstein

section General

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {f : E → F}

/-- Directional derivative with the direction held fixed. -/
def D (p : E) (f : E → F) (x : E) := fderiv ℝ f x p

theorem smooth_D (hf : ContDiff ℝ ∞ f) (p : E) : ContDiff ℝ ∞ (D p f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem D_comm (hf : ContDiffAt ℝ ∞ f x) (p q : E) :
    D p (D q f) x = D q (D p f) x := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have he (p q : E) : D p (D q f) x = fderiv ℝ (fderiv ℝ f) x p q := by
    unfold D
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const q x)).fderiv]
    simp
  rw [he, he, hf.isSymmSndFDerivAt h2 p q]

theorem D_inner_const {g : E → Velocity} (hg : DifferentiableAt ℝ g x) (p : E) (w : Velocity) :
    D p (fun y => ⟪g y,w⟫_ℝ) x = ⟪D p g x,w⟫_ℝ := by
  rw [D, fderiv_inner_apply ℝ hg (differentiableAt_const _)]
  simp [D]

theorem D_norm_sq {g : E → Velocity} (hg : DifferentiableAt ℝ g x) (p : E) :
    D p (fun y => ‖g y‖ ^ 2) x = 2 * ⟪D p g x,g x⟫_ℝ := by
  simp only [D, ← real_inner_self_eq_norm_sq, fderiv_inner_apply ℝ hg hg,
    real_inner_comm (g x), two_mul]

theorem D_sum {s : Finset (Fin 3)} {g : Fin 3 → E → ℝ}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (p : E) :
    D p (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, D p (g i) x := by
  unfold D
  rw [fderiv_fun_sum (fun i _ => hg i)]
  simp

/-- Differentiate the two arguments independently along the diagonal. -/
theorem D_diagonal {g : E → E → ℝ} (hg : DifferentiableAt ℝ (Function.uncurry g) (x,x))
    (p : E) : D p (fun y => g y y) x =
      D p (fun y => g y x) x + D p (fun y => g x y) x := by
  have i := hasFDerivAt_id (𝕜 := ℝ) x
  have z := hasFDerivAt_const (𝕜 := ℝ) x x
  have he : D p (fun y => g y y) x = fderiv ℝ (Function.uncurry g) (x,x) (p,p) :=
    DFunLike.congr_fun (hg.hasFDerivAt.comp x (f := fun y => (y,y)) (i.prodMk i)).fderiv p
  have hl : D p (fun y => g y x) x = fderiv ℝ (Function.uncurry g) (x,x) (p,0) :=
    DFunLike.congr_fun (hg.hasFDerivAt.comp x (f := fun y => (y,x)) (i.prodMk z)).fderiv p
  have hr : D p (fun y => g x y) x = fderiv ℝ (Function.uncurry g) (x,x) (0,p) :=
    DFunLike.congr_fun (hg.hasFDerivAt.comp x (z.prodMk i)).fderiv p
  rw [he, hl, hr, ← map_add]
  simp

end General

variable {f : Velocity → ℝ}

theorem gradient_inner (f : Velocity → ℝ) (x p : Velocity) :
    ⟪gradient f x,p⟫_ℝ = D p f x := by
  rw [gradient, toDual_symm_apply, D]

theorem smooth_gradient (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  (toDual ℝ Velocity).symm.contDiff.comp (hf.fderiv_right (by simp))

theorem hessian_symmetric (hf : ContDiff ℝ ∞ f) (x p q : Velocity) :
    ⟪D p (gradient f) x,q⟫_ℝ = ⟪D q (gradient f) x,p⟫_ℝ := by
  have hd := (smooth_gradient hf).differentiable (by simp) x
  rw [← D_inner_const hd, ← D_inner_const hd]
  simp only [gradient_inner]
  exact D_comm hf.contDiffAt p q

theorem directionalSecond_D (hf : ContDiff ℝ ∞ f) (v w : Velocity) :
    directionalSecond f v w = D w (D w f) v := by
  let γ := fun r : ℝ => v + r • w
  have hd := hf.differentiable (by simp)
  have he : deriv (f ∘ γ) = (D w f) ∘ γ :=
    funext fun r => ((hd (γ r)).hasFDerivAt.comp_hasDerivAt r (velocity_line_deriv v w r)).deriv
  have hD := (smooth_D hf w).differentiable (by simp) (γ 0)
  change deriv (deriv (f ∘ γ)) 0 = _
  rw [he, (hD.hasFDerivAt.comp_hasDerivAt 0 (velocity_line_deriv v w 0)).deriv]
  simp [γ,D]

theorem laplacian_hessian (hf : ContDiff ℝ ∞ f) (S : DiffusionFrame) (v : Velocity) :
    frameLaplacian S f v = frameHessian S (fderiv ℝ (gradient f) v) := by
  refine sum_congr rfl fun k _ => ?_
  rw [directionalSecond_D hf]
  have hd := (smooth_gradient hf).differentiable (by simp) v
  simpa only [gradient_inner] using D_inner_const hd (S k) (S k)

end FengWangKac.Bernstein
