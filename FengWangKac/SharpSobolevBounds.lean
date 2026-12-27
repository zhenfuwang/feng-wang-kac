import FengWangKac.SharpSobolevWeak

/-! # Pointwise derivative estimates uniform in the mollification radius -/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
variable {a : Velocity → Velocity} {b : Velocity → Velocity →L[ℝ] Velocity}

theorem bracket_ball (h : z ∈ closedBall x (radius n)) :
    bracket z ≤ 2 * bracket x := by
  have hd : ‖z-x‖ ≤ radius n := by rw [← dist_eq_norm]; exact mem_closedBall.mp h
  exact (bracket_le_dist_add z x).trans (by linarith [bracket_ge_one x,radius_le n])

theorem vector_bound (hB : 0 ≤ B) (h : ∀ p : Velocity, |⟪x,p⟫_ℝ| ≤ B * ‖p‖) :
    ‖x‖ ≤ B := by
  rcases (norm_nonneg x).eq_or_lt with he|he
  · rwa [← he]
  have ht := h x
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at ht
  exact le_of_mul_le_mul_right ht he

theorem WeakLog.gradient_bound (h : WeakLog J K u a b) (hu : Continuous u)
    (hJ : 0 ≤ J) (n : ℕ) (x : Velocity) :
    ‖gradient (convolve (kernel n) u) x‖ ≤ 2*J*bracket x := by
  have hb := bracket_pos x
  apply vector_bound (by positivity)
  intro p
  rw [gradient_inner,h.first_convolution hu]
  apply convolution_bound (h.first p).1
  filter_upwards [h.grad] with z hz
  intro he
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hz.trans ?_) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left (bracket_ball he) hJ).trans_eq (by ring)

theorem WeakLog.hessian_bound (h : WeakLog J K u a b) (hu : Continuous u)
    (hK : 0 ≤ K) (n : ℕ) (x : Velocity) :
    ‖fderiv ℝ (gradient (convolve (kernel n) u)) x‖ ≤ 4*K*bracket x^2 := by
  have hd := (smooth_gradient (convolve_smooth (regular n) (compact n) hu)).differentiable
    (by simp) x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  apply vector_bound (by positivity)
  intro p
  change |⟪D q (gradient (convolve (kernel n) u)) x,p⟫_ℝ| ≤ _
  rw [← D_inner_const hd]
  simp only [gradient_inner,h.second_convolution hu]
  apply convolution_bound (h.second p q).1
  filter_upwards [h.hess] with z hz
  intro he
  have hb := bracket_pos z
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((b z).le_opNorm q).trans (mul_le_mul_of_nonneg_right (hz.trans ?_) (norm_nonneg _)))
    (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (bracket_ball he) 2)
    hK).trans_eq (by ring)

end FengWangKac.Sharp.Sobolev
