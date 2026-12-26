import FengWangKac.InitialCoupling
import FengWangKac.InitialDifferenceTest
import FengWangKac.InitialSharpDifference

/-!
# Local second differences of the reaction term

A bound on the density Hessian controls the centered difference of
the density. The two additional squares in the centered difference
of the quadratic reaction cost only the local gradient bound.
-/

noncomputable section
open Real Metric InnerProductSpace
open scoped ContDiff

namespace FengWangKac.InitialCoupling
open Bernstein InitialDifference

variable {l L G R K : ℝ} {f : Velocity → ℝ} {x h : Velocity}

theorem density_upper (hl : 0 < l) (hL : 0 < L) (hc : Continuous f)
    (hp : GaussianProfile l L f) (x : Velocity) : f x ≤ L :=
  (hp.pointwise_bounds hc x).2.trans (mul_le_of_le_one_right hL.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le)
      (sq_nonneg _))))

theorem gradient_local (hl : 0 < l) (hL : 0 < L) (hG : 0 < G) (hd : Differentiable ℝ f)
    (hp : GaussianProfile l L f) (hg : ∀ v, ‖logGradient f v‖ ≤ G * bracket v)
    (z : Velocity) (hz : ‖z‖ ≤ R+1) :
    ‖fderiv ℝ f z‖ ≤ L * (G * (R+2)) := by
  have hb : bracket z ≤ R + 2 := by
    have h := bracket_le_dist_add z 0
    rw [sub_zero,show bracket 0 = 1 by simp [bracket]] at h
    linarith only [h,hz]
  have he : ‖gradient f z‖ = ‖fderiv ℝ f z‖ := (toDual ℝ Velocity).symm.norm_map _
  rw [← he,gradient_eq_density_smul_logGradient hd hp.pos,norm_smul,
    Real.norm_of_nonneg (hp.pos z).le]
  exact mul_le_mul (density_upper hl hL hd.continuous hp z)
    ((hg z).trans (mul_le_mul_of_nonneg_left hb hG.le)) (norm_nonneg _) hL.le

theorem reaction_bound (hl : 0 < l) (hL : 0 < L) (hG : 0 < G) (hf : ContDiff ℝ ∞ f)
    (hp : GaussianProfile l L f) (hg : ∀ v, ‖logGradient f v‖ ≤ G * bracket v)
    (hk : ∀ v, ‖v‖ ≤ R+1 → ‖fderiv ℝ (gradient f) v‖ ≤ K)
    (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1) :
    |diff (fun v => f v ^ 2) x h| ≤
      (2 * L * K + 2 * (L * (G * (R+2))) ^ 2) * ‖h‖ ^ 2 := by
  let J := L * (G * (R+2))
  have hd := hf.differentiable (by simp)
  have ht (z) (hz : z ∈ closedBall x ‖h‖) : ‖z‖ ≤ R+1 := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact (norm_le_norm_sub_add z x).trans (by linarith only [hz,hx,hh])
  have he := InitialSharp.second_difference_bound hd x h
    (fun z _ => (smooth_gradient hf).differentiable (by simp) z)
    (fun z hz => hk z (ht z hz))
  have h₁ (z) (hz : ‖z-x‖ = ‖h‖) : (f z - f x) ^ 2 ≤ J ^ 2 * ‖h‖ ^ 2 := by
    have hm : z ∈ closedBall x ‖h‖ := by rw [mem_closedBall,dist_eq_norm,hz]
    have hab := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) (fun y hy => gradient_local hl hL hG hd hp hg y (ht y hy))
      (mem_closedBall_self (norm_nonneg _)) hm
    rw [hz,Real.norm_eq_abs] at hab
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have h₂ := h₁ (x+h) (by rw [add_sub_cancel_left])
  have h₃ := h₁ (x-h) (by rw [sub_right_comm,sub_self,zero_sub,norm_neg])
  obtain ⟨ha,hb⟩ := abs_le.mp he
  have hu := density_upper hl hL hf.continuous hp x
  have hc := mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans he)
  change |f (x+h)^2 + f (x-h)^2 - 2 * f x^2| ≤ (2 * L * K + 2 * J^2) * ‖h‖^2
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha (hp.pos x).le,hc,
      sq_nonneg (f (x+h)-f x),sq_nonneg (f (x-h)-f x),sq_nonneg (J * ‖h‖)]
  · linarith only [mul_le_mul_of_nonneg_left hb (hp.pos x).le,hc,h₂,h₃]

end FengWangKac.InitialCoupling
