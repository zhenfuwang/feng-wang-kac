import FengWangKac.RotationCommutation
import FengWangKac.RotationKernelBound
import FengWangKac.RotationDecomposition

/-!
# A regularized one-pair generator

In the relative velocity coordinate the collision acts by the angular
Laplacian times a radial coefficient. We keep the time step separate,
so it can also include the normalization of the pair generator.
-/

noncomputable section
open Real Finset Filter
open scoped ContDiff InnerProductSpace Topology

namespace FengWangKac.KacFisherPropagation
open Rotation Rotation.Solid

def rate (s : ℝ) (x : Velocity) := ‖x‖ ^ 2 * core s x

def resolvent (s h : ℝ) (g : Velocity → ℝ) (x : Velocity) :=
  g x - h * (rate s x * lap g x)

variable {s h : ℝ} {f g : Velocity → ℝ}

theorem rate_nonneg (hs : 0 < s) (x : Velocity) : 0 ≤ rate s x :=
  mul_nonneg (sq_nonneg _) (core_pos hs x).le

theorem rate_smooth (hs : 0 < s) : ContDiff ℝ ∞ (rate s) :=
  rad_smooth.mul (core_smooth hs)

theorem rate_even (s : ℝ) (x : Velocity) : rate s (-x) = rate s x := by
  simp [rate,core]

theorem rate_tangent (hs : 0 < s) (i : Fin 3) (x : Velocity) : X i (rate s) x = 0 := by
  change Bernstein.D (rot i x) (rate s) x = _
  rw [← Bernstein.gradient_inner]
  unfold rate
  rw [core_gradient hs,real_inner_smul_left,
    Commutation.perpendicular,mul_zero]

theorem rate_le (hs : 0 < s) (x : Velocity) : rate s x ≤ (‖x‖^3)⁻¹ :=
  core_le hs x

theorem rate_tendsto (x : Velocity) :
    Tendsto (fun s => rate s x) (𝓝[>] 0) (𝓝 ((‖x‖^3)⁻¹)) := by
  by_cases hx : x = 0
  · simp [rate,hx]
  rw [← core_zero]
  have hd : ContinuousAt (fun s => rate s x) 0 := by
    have hp : (0:ℝ) + ‖x‖^2 ≠ 0 := by rw [zero_add]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    unfold rate core
    fun_prop (disch := exact hp)
  exact hd.continuousWithinAt

theorem lap_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lap g) :=
  ContDiff.sum fun i _ => X_smooth i (X_smooth i hg)

theorem resolvent_smooth (hs : 0 < s) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (resolvent s h g) :=
  hg.sub (contDiff_const.mul ((rate_smooth hs).mul (lap_smooth hg)))

theorem X_reflect (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    X i (fun y => g (-y)) = fun x => X i g (-x) := by
  funext x
  have hd := (hg.differentiable (by simp) (-x)).hasFDerivAt.comp x
    (f := fun y : Velocity => -y) (hasFDerivAt_id x).neg
  change fderiv ℝ (g ∘ (fun y => -y)) x _ = _
  rw [hd.fderiv]
  simp [X,rot]

theorem resolvent_reflect (hg : ContDiff ℝ ∞ g) (s h : ℝ) (x : Velocity) :
    resolvent s h (fun y => g (-y)) x = resolvent s h g (-x) := by
  simp only [resolvent,lap,X_reflect hg,X_reflect (X_smooth _ hg),rate_even]

theorem resolvent_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s h : ℝ) (x : Velocity) :
    resolvent s h (fun y => f y - g y) x = resolvent s h f x - resolvent s h g x := by
  have hm : (fun y => f y - g y) = fun y => f y + (-1) * g y := by simp [sub_eq_add_neg]
  rw [hm,resolvent,lap_plus hf (contDiff_const.mul hg),lap_product contDiff_const hg,lap_scalar]
  simp only [resolvent,pair,X_scalar,zero_mul,sum_const_zero]
  ring

end FengWangKac.KacFisherPropagation
