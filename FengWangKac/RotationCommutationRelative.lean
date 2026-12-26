import FengWangKac.RotationCommutationBasic
import FengWangKac.RotationCommutationSkew

/-!
# Linearization in the rotating coordinate

Differentiating a rotation field in a fixed direction contributes a
constant vector field. Its contributions to the trace and the square
of the gradient vanish by skew symmetry.
-/

noncomputable section
open Finset
open scoped ContDiff

namespace FengWangKac.Rotation
open Bernstein

variable {h : Velocity → ℝ}

namespace Commutation

theorem D_X (hh : ContDiff ℝ ∞ h) (i : Fin 3) (p v : Velocity) :
    D p (X i h) v = X i (D p h) v + D (rot i p) h v := by
  let F := fun x y : Velocity => D (rot i y) h x
  have hj : ContDiff ℝ ∞ (Function.uncurry F) :=
    ((hh.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
      ((rot_smooth i).comp contDiff_snd)
  have hs : D p (fun y => F v y) v = D (rot i p) h v := by
    let A := (fderiv ℝ h v).comp (cross (axis i)).toContinuousLinearMap
    exact DFunLike.congr_fun (A.hasFDerivAt (x := v)).fderiv p
  change D p (fun y => F y y) v = _
  rw [D_diagonal (g := F) (hj.differentiable (by simp) (v,v)),hs]
  exact congrArg (· + D (rot i p) h v) (D_comm hh.contDiffAt p (rot i v))

theorem D_D_X (hh : ContDiff ℝ ∞ h) (i : Fin 3) (p v : Velocity) :
    D p (D p (X i h)) v = X i (D p (D p h)) v + 2 * D (rot i p) (D p h) v := by
  have h₁ := (X_smooth i (smooth_D hh p)).differentiable (by simp) v
  have h₂ := (smooth_D hh (rot i p)).differentiable (by simp) v
  rw [show D p (X i h) = _ from funext (D_X hh i p)]
  have he : D p (fun y => X i (D p h) y + D (rot i p) h y) v =
      D p (X i (D p h)) v + D p (D (rot i p) h) v := by
    rw [D,fderiv_fun_add h₁ h₂]
    rfl
  rw [he,D_X (smooth_D hh p),D_comm hh.contDiffAt p (rot i p)]
  ring

end Commutation
open Commutation

theorem X_variation (hh : ContDiff ℝ ∞ h) (i : Fin 3) (r : Velocity) :
    X i (variation h) r = linearVariation h (X i h) r := by
  have ha (j : Fin 3) := (smooth_D hh (axis j)).differentiable (by simp) r
  have hb (j : Fin 3) := (smooth_D (smooth_D hh (axis j)) (axis j)).differentiable (by simp) r
  change D (rot i r) (variation h) r = _
  rw [show variation h = _ from funext (variation_eq h),derivative ha hb,linear_eq]
  have he (j : Fin 3) :
      -D (axis j) (D (axis j) (X i h)) r - D (axis j) h r * D (axis j) (X i h) r =
      (-D (rot i r) (D (axis j) (D (axis j) h)) r -
        D (axis j) h r * D (rot i r) (D (axis j) h) r) -
      2 * D (rot i (axis j)) (D (axis j) h) r -
      D (axis j) h r * D (rot i (axis j)) h r := by
    rw [D_D_X hh,D_X hh]
    unfold X D
    ring
  simp_rw [he]
  conv_rhs => rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,hessian_cancel hh,square_cancel,
    mul_zero,sub_zero,sub_zero]

end FengWangKac.Rotation
