import FengWangKac.LandauStageMomentBound
import FengWangKac.FisherScoreGradient

/-! # Exact time equations for the absolute density and gradient squares -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Flow

theorem gradientSquare_equation (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (hd : ∀ p, Differentiable ℝ (fun x => landauQuadratic (u t) x p)) (v : Velocity) :
    let p := _root_.gradient (u t) v
    let H := fderiv ℝ (_root_.gradient (u t)) v
    scoreOperator (σ t v) 0 (fun s => gradientSquare (u s)) t v =
      -2 * (∑ i, ‖H (σ t v i)‖ ^ 2) +
      2 * fderiv ℝ (fun x => frameHessian (σ t x) H) v p +
      32 * π * u t v * ‖p‖ ^ 2 := by
  let a := fun x y => frameLaplacian (σ t x) (u t) y
  let p := _root_.gradient (u t) v
  have hf : ContDiff ℝ ∞ (u t) := smooth_space h.smooth ht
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
      (fun x => frameHessian (σ t x) (fderiv ℝ (_root_.gradient (u t)) v)) :=
    funext fun _ => laplacian_hessian hf _ _
  rw [h₃] at h₁
  have ht' : deriv (fun s => gradientSquare (u s) v) t =
      2 * D p (fun x => deriv (fun s => u s x) t) v := time_squared_gradient h.smooth ht v
  simp_rw [h.equation t ht hts] at ht'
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

theorem square_equation (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S) (v : Velocity) :
    scoreOperator (σ t v) 0 (fun s x => u s x * u s x) t v =
      16 * π * u t v ^ 3 - 2 * frameQuadratic (σ t v) (_root_.gradient (u t) v) := by
  have hc := h.space t ht
  have hd := h.time t ht v
  rw [scoreOperator_mul hc hc hd hd, frameBilinear_self,scoreOperator,
    show frameBilinear (σ t v) 0 _ = 0 by simp [frameBilinear],h.equation t ht hts]
  ring

end Flow

end Stage

end Landau

end FengWangKac
