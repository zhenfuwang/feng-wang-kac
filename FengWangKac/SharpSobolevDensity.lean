import FengWangKac.SharpSobolevExponential

/-! # Local Lipschitz constants for the gradient of the actual density -/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
variable {a : Velocity → Velocity} {b : Velocity → Velocity →L[ℝ] Velocity}

def curvature (J K : ℝ) := exp 1 * (4*K + (2*J)^2)

theorem curvature_pos (hK : 0 < K) (J : ℝ) : 0 < curvature J K := by
  unfold curvature
  positivity

theorem exp_gradient_tendsto (hu : Continuous u) (hd : Differentiable ℝ u)
    {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop)
    (ht : Tendsto (fun m => gradient (convolve (kernel (ι m)) u) x)
      atTop (𝓝 (gradient u x))) :
    Tendsto (fun m => gradient (fun z => exp (convolve (kernel (ι m)) u z)) x)
      atTop (𝓝 (gradient (fun z => exp (u z)) x)) := by
  have hs (n : ℕ) := (convolve_smooth (regular n) (compact n) hu).differentiable (by simp)
  simp_rw [exp_gradient (hs _),exp_gradient hd]
  exact ((convolve_tendsto hu x).comp hι).rexp.smul ht

theorem WeakLog.density_lip (h : WeakLog J K u a b) (hu : Continuous u) (hJ : 0 ≤ J)
    (hK : 0 ≤ K) (hb : ∀ w ∈ closedBall z R, curvature J K * bracket w^2 * exp (u w) ≤ B)
    (hx : x ∈ closedBall z R) (hy : y ∈ closedBall z R) :
    ‖gradient (fun w => exp (u w)) x - gradient (fun w => exp (u w)) y‖ ≤ B * ‖x-y‖ := by
  obtain ⟨_,_,ι,hι,hi,hj⟩ := h.pair hu hJ hK x y
  have h₁ := exp_gradient_tendsto hu (h.diff hu hJ hK) hι hi
  have h₂ := exp_gradient_tendsto hu (h.diff hu hJ hK) hι hj
  refine le_of_tendsto (h₁.sub h₂).norm ?_
  filter_upwards [hι.eventually (convolution_upper hu z R)] with m hm
  have hd := convolve_smooth (regular (ι m)) (compact (ι m)) hu
  have he := (smooth_gradient hd.exp).differentiable (by simp)
  refine (convex_closedBall z R).norm_image_sub_le_of_norm_fderiv_le (fun w _ => he w)
    (fun w hw => ?_) hy hx
  refine (exp_hessian hd (h.gradient_bound hu hJ (ι m) w)
    (h.hessian_bound hu hK (ι m) w)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hm w hw) (by positivity)).trans ?_
  refine le_trans ?_ (hb w hw)
  unfold curvature
  exact le_of_eq (by ring)

end FengWangKac.Sharp.Sobolev
