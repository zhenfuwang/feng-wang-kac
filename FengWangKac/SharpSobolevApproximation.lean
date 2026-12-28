import FengWangKac.SharpSobolevBounds

/-! # Approximate logarithms without a continuous trace -/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
variable {a : Velocity → Velocity} {b : Velocity → Velocity →L[ℝ] Velocity}

open ContinuousLinearMap
open scoped Convolution

theorem ae_limit (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => convolve (kernel n) u x) atTop (𝓝 (u x)) := by
  have he (n : ℕ) (x : Velocity) :
      convolve (kernel n) u x = (kernel n ⋆[lsmul ℝ ℝ, volume] u) x :=
    by rw [convolution_lsmul_swap]; rfl
  simp_rw [he]
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat ?_ hu
  filter_upwards with n
  change radius n ≤ 2 * (radius n / 2)
  exact le_of_eq (by ring)

theorem WeakLog.approximation_derivative (h : WeakLog J K u a b)
    (hu : LocallyIntegrable u volume) (hJ : 0 ≤ J) (n : ℕ) (x : Velocity) :
    ‖fderiv ℝ (convolve (kernel n) u) x‖ ≤ 2 * J * bracket x := by
  have hb := bracket_pos x
  have hc : ContDiff ℝ 1 (kernel n) := (regular n).of_le (by simp)
  refine opNorm_le_bound _ (by positivity) fun p => ?_
  have hm := (h.first p).move (regular n) (compact n) x
  rw [convolve_eq,((compact n).hasFDerivAt_convolution_right _ hu hc x).fderiv,
    convolution_precompR_apply _ hu ((compact n).fderiv ℝ) (hc.continuous_fderiv le_rfl)]
  change ‖(u ⋆[lsmul ℝ ℝ, volume] D p (kernel n)) x‖ ≤ 2 * J * bracket x * ‖p‖
  rw [← congrFun (convolve_eq (D p (kernel n)) u) x,hm,Real.norm_eq_abs]
  apply convolution_bound (h.first p).1
  filter_upwards [h.grad] with z hz
  intro he
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hz.trans ?_) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left (bracket_ball he) hJ).trans_eq (by ring)

theorem WeakLog.approximation_bound (h : WeakLog J K u a b)
    (hu : LocallyIntegrable u volume) (hJ : 0 ≤ J) (n : ℕ) (hy : dist y x ≤ 1) :
    dist (convolve (kernel n) u y) (convolve (kernel n) u x) ≤
      2 * J * (2 * bracket x) * dist y x := by
  have hd : ContDiff ℝ ∞ (convolve (kernel n) u) := by
    rw [convolve_eq]
    exact (compact n).contDiff_convolution_right _ hu (regular n)
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  refine (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) ?_
    (mem_closedBall_self zero_le_one) (mem_closedBall.mpr hy)
  intro z hz
  exact (h.approximation_derivative hu hJ n z).trans
    (mul_le_mul_of_nonneg_left (bracket_ball (n := 0) (by simpa [radius] using hz))
      (by positivity))

end FengWangKac.Sharp.Sobolev
