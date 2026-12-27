import FengWangKac.SharpSobolevGradient
import FengWangKac.Defect

/-! # Exponentials of the mollified logarithm on compact velocity balls -/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
variable {a : Velocity → Velocity} {b : Velocity → Velocity →L[ℝ] Velocity}

theorem convolution_upper (hu : Continuous u) (x : Velocity) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall x R, exp (convolve (kernel n) u z) ≤ exp 1 * exp (u z) := by
  have ht : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := (isCompact_closedBall x (R+1)).uniformContinuousOn_of_continuous hu.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp hc 1 zero_lt_one
  filter_upwards [ht.eventually (ge_mem_nhds hδ)] with n hn
  intro z hz
  rw [← Real.exp_add,Real.exp_le_exp]
  have ha := (shift_smooth (regular n) z).continuous
  have hb := shift_compact n z
  have hi : Integrable (fun w => shift (kernel n) z w * u w) :=
    hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport ha hb
  have hj := (ha.integrable_of_hasCompactSupport (μ := volume) hb).mul_const (1 + u z)
  refine (integral_mono hi hj ?_).trans_eq ?_
  swap
  · rw [integral_mul_const,shift_mass,one_mul]
  intro w
  by_cases he : shift (kernel n) z w = 0
  · simp [he]
  have hw := shift_support n z he
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp ((le_abs_self _).trans ?_)) (nonneg _ _)
  rw [← Real.dist_eq]
  have hd' : dist w z ≤ radius n := mem_closedBall.mp hw
  have h₁ := mem_closedBall.mp hz
  refine hd w ?_ z (closedBall_subset_closedBall (by linarith : R ≤ R+1) hz) (hd'.trans hn)
  rw [mem_closedBall]
  exact (dist_triangle w z x).trans (by linarith [radius_le n])

theorem exp_gradient (hd : Differentiable ℝ u) (x : Velocity) :
    gradient (fun y => exp (u y)) x = exp (u x) • gradient u x := by
  have he : logDensity (fun y => exp (u y)) = u := funext fun _ => Real.log_exp _
  rw [gradient_eq_density_smul_logGradient hd.exp (fun _ => exp_pos _),logGradient,he]

theorem exp_hessian (hu : ContDiff ℝ ∞ u)
    (hg : ‖gradient u x‖ ≤ J * bracket x)
    (hh : ‖fderiv ℝ (gradient u) x‖ ≤ K * bracket x^2) :
    ‖fderiv ℝ (gradient (fun z => exp (u z))) x‖ ≤
      (K + J^2) * bracket x^2 * exp (u x) := by
  let g := fun z => exp (u z)
  have hd := hu.differentiable (by simp)
  have he : gradient g = g • gradient u := funext (exp_gradient hd)
  have hdf : ‖fderiv ℝ g x‖ ≤ g x * (J * bracket x) := by
    have h : ‖gradient g x‖ = ‖fderiv ℝ g x‖ :=
      (InnerProductSpace.toDual ℝ Velocity).symm.norm_map _
    rw [← h,show gradient g x = g x • gradient u x from exp_gradient hd _,norm_smul,
      Real.norm_of_nonneg (show 0 ≤ g x from (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left hg (exp_pos _).le
  change ‖fderiv ℝ (gradient g) x‖ ≤ _ * g x
  rw [he,fderiv_smul (show DifferentiableAt ℝ g x from hd.exp x)
    ((smooth_gradient hu).differentiable (by simp) x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply,Real.norm_of_nonneg
    (show 0 ≤ g x from (exp_pos _).le)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (show 0 ≤ g x from (exp_pos _).le))
    (mul_le_mul hdf hg (norm_nonneg _) ((norm_nonneg _).trans hdf))).trans_eq (by ring)

end FengWangKac.Sharp.Sobolev
