import FengWangKac.KacFisherPropagationKernel

/-!
# Rotations and the tangent to Fisher information

The first variation is pointwise, before integration in velocity.
This form makes localization by arbitrary invariant weights possible
without any derivative cost from the localization.
-/

noncomputable section
open Finset Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacFisherPropagation
open Rotation Rotation.Commutation Bernstein

variable {f g w : Velocity → ℝ}

def metric (f g : Velocity → ℝ) (x : Velocity) :=
  ⟪gradient f x,gradient g x⟫_ℝ

def tangent (f g : Velocity → ℝ) (x : Velocity) :=
  2 * metric f g x - metric f f x * g x

theorem metric_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (metric f g) :=
  (smooth_gradient hf).inner ℝ (smooth_gradient hg)

theorem tangent_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (tangent f g) :=
  (contDiff_const.mul (metric_smooth hf hg)).sub ((metric_smooth hf hf).mul hg)

theorem metric_eq (f g : Velocity → ℝ) (x : Velocity) :
    metric f g x = ∑ j, D (axis j) f x * D (axis j) g x := by
  rw [metric,real_inner_comm]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,← component]
  rfl

private theorem mixed_cancel (i : Fin 3) (f g : Velocity → ℝ) (x : Velocity) :
    (∑ j, (D (rot i (axis j)) f x * D (axis j) g x +
      D (axis j) f x * D (rot i (axis j)) g x)) = 0 := by
  refine Eq.trans ?_ (cancel i (fun j k => D (axis k) f x * D (axis j) g x +
    D (axis j) f x * D (axis k) g x) (fun _ _ => add_comm _ _))
  refine sum_congr rfl fun j _ => ?_
  rw [D_expand f x (rot i (axis j)),D_expand g x (rot i (axis j)),sum_mul,mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem X_metric (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Velocity) :
    X i (metric f g) x = metric (X i f) g x + metric f (X i g) x := by
  have hd (j : Fin 3) := ((smooth_D hf (axis j)).mul (smooth_D hg (axis j))).differentiable
    (by simp) x
  rw [show metric f g = _ from funext (metric_eq f g),metric_eq,metric_eq]
  change D (rot i x) (fun y => ∑ j, D (axis j) f y * D (axis j) g y) x = _
  rw [D_sum hd,← sum_add_distrib]
  refine Eq.trans (add_zero _).symm ?_
  rw [← mixed_cancel i f g x,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change X i (fun y => D (axis j) f y * D (axis j) g y) x + _ = _
  rw [X_mul i (smooth_D hf _) (smooth_D hg _),D_X hf,D_X hg]
  ring

theorem X_tangent (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Velocity) :
    X i (tangent f g) x = tangent f (X i g) x +
      2 * (metric (X i f) g x - metric (X i f) f x * g x) := by
  have ha := (contDiff_const (c := (2:ℝ))).mul (metric_smooth hf hg)
  have hb := (metric_smooth hf hf).mul hg
  have he : metric f (X i f) x = metric (X i f) f x := real_inner_comm _ _
  unfold tangent
  rw [X,fderiv_fun_sub (ha.differentiable (by simp) x) (hb.differentiable (by simp) x),
    ContinuousLinearMap.sub_apply]
  change X i (fun y => 2 * metric f g y) x - X i (fun y => metric f f y * g y) x = _
  rw [X_mul i contDiff_const (metric_smooth hf hg),X_mul i (metric_smooth hf hf) hg,
    Solid.X_scalar,X_metric hf hg,X_metric hf hf,he]
  ring

theorem tangent_rotation (hw : ContDiff ℝ ∞ w) (ht : ∀ i x, X i w x = 0)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (i : Fin 3) (x : Velocity) :
    X i (tangent (logDensity f) (fun y => w y * X i f y)) x =
      tangent (logDensity f) (fun y => w y * X i (X i f) y) x +
      2 * (f x * variationCost w (X i (logDensity f)) x) := by
  have hl : ContDiff ℝ ∞ (logDensity f) := hf.log fun x => (hp x).ne'
  have he : X i (fun y => w y * X i f y) = fun y => w y * X i (X i f) y := by
    funext y
    rw [X_mul i hw (X_smooth i hf),ht,zero_mul,zero_add]
  have hx : X i f = fun y => f y * X i (logDensity f) y := by
    funext y
    unfold X logDensity
    rw [fderiv.log (hf.differentiable (by simp) y) (hp y).ne']
    simp [(hp y).ne']
  rw [X_tangent hl (hw.mul (X_smooth i hf)),he]
  refine congrArg (_ + ·) (congrArg ((2:ℝ) * ·) ?_)
  rw [hx,metric,metric,variationCost,velocity_gradient_mul (hw.differentiable (by simp) x)
    ((hf.mul (X_smooth i hl)).differentiable (by simp) x),velocity_gradient_mul
    (hf.differentiable (by simp) x) ((X_smooth i hl).differentiable (by simp) x),
    gradient_eq_density_smul_logGradient (hf.differentiable (by simp)) hp]
  simp only [logGradient,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (gradient w x)]
  ring

end FengWangKac.KacFisherPropagation
