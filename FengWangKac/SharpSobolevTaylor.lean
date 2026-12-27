import FengWangKac.SharpSobolevBounds

/-! # Differentiability at a limit of gradients with a uniform quadratic error -/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
variable {a : Velocity → Velocity} {b : Velocity → Velocity →L[ℝ] Velocity}
open InnerProductSpace

theorem remainder (hu : ContDiff ℝ ∞ u)
    (hd : ∀ z ∈ closedBall x 1, ‖fderiv ℝ (gradient u) z‖ ≤ B)
    (hy : ‖y‖ ≤ 1) :
    |u (x+y) - u x - ⟪gradient u x,y⟫_ℝ| ≤ B * ‖y‖^2 := by
  have hb (z : Velocity) (hz : z ∈ closedBall x ‖y‖) :
      ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ B * ‖y‖ := by
    have h := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (smooth_gradient hu).differentiable (by simp) z) hd
      (mem_closedBall_self zero_le_one) (closedBall_subset_closedBall hy hz)
    have he : ‖z-x‖ ≤ ‖y‖ := by rw [← dist_eq_norm]; exact mem_closedBall.mp hz
    have hB := (norm_nonneg _).trans (hd x (mem_closedBall_self zero_le_one))
    simp only [gradient,← map_sub,LinearIsometryEquiv.norm_map] at h
    exact h.trans (mul_le_mul_of_nonneg_left he hB)
  have ht := (convex_closedBall x ‖y‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hu.differentiable (by simp) z) hb (mem_closedBall_self (norm_nonneg _))
    (by simp [mem_closedBall,dist_eq_norm] : x+y ∈ closedBall x ‖y‖)
  rw [add_sub_cancel_left,Real.norm_eq_abs] at ht
  rw [gradient_inner,D,sq,← mul_assoc]
  exact ht

theorem derivative_of_remainder (hu : ∀ y : Velocity, ‖y‖ ≤ 1 →
    |u (x+y) - u x - ⟪p,y⟫_ℝ| ≤ B * ‖y‖^2) :
    HasFDerivAt u (toDual ℝ Velocity p) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have h₁ : ∀ᶠ w : Velocity in 𝓝 0, ‖w‖ < 1 :=
    (continuous_norm.tendsto (0 : Velocity)).eventually (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ w : Velocity in 𝓝 0, B * ‖w‖ < ε :=
    ((continuous_const.mul continuous_norm).tendsto (0 : Velocity)).eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [h₁,h₂] with w hw hw'
  rw [Real.norm_eq_abs]
  refine (hu w hw.le).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw'.le (norm_nonneg _)

theorem WeakLog.limit_gradient (h : WeakLog J K u a b) (hu : Continuous u) (hK : 0 ≤ K)
    {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop)
    (hp : Tendsto (fun m => gradient (convolve (kernel (ι m)) u) x) atTop (𝓝 p)) :
    DifferentiableAt ℝ u x ∧ gradient u x = p := by
  let B := 4*K*(2*bracket x)^2
  have hd (n : ℕ) (z : Velocity) (hz : z ∈ closedBall x 1) :
      ‖fderiv ℝ (gradient (convolve (kernel n) u)) z‖ ≤ B := by
    have he : bracket z ≤ 2 * bracket x :=
      bracket_ball (n := 0) (by simpa [radius] using hz)
    refine (h.hessian_bound hu hK n z).trans ?_
    have hb := bracket_pos z
    unfold B
    gcongr
  have ht (y : Velocity) (hy : ‖y‖ ≤ 1) :
      |u (x+y) - u x - ⟪p,y⟫_ℝ| ≤ B*‖y‖^2 := by
    have hc := (((convolve_tendsto hu (x+y)).comp hι).sub ((convolve_tendsto hu x).comp hι)).sub
      (hp.inner (tendsto_const_nhds (x := y)))
    exact le_of_tendsto hc.abs (Eventually.of_forall fun m =>
      remainder (convolve_smooth (regular _) (compact _) hu) (hd (ι m)) hy)
  have h' := derivative_of_remainder ht
  refine ⟨h'.differentiableAt,?_⟩
  rw [gradient,h'.fderiv,LinearIsometryEquiv.symm_apply_apply]

end FengWangKac.Sharp.Sobolev
