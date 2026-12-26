import FengWangKac.MomentGrowthDerivatives

/-!
# Finite-interval Gaussian domination of moments

Only an upper envelope on the time interval in question is required.
An arbitrary natural power is absorbed by half of its Gaussian decay.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.MomentGrowth

variable {A α : ℝ}

theorem gaussian_power (k : ℕ) (A : ℝ) (hα : 0 < α) :
    Integrable (fun v => bracket v ^ k * (A * exp (-α * ‖v‖ ^ 2))) := by
  let r := 2 * ((k:ℝ)+1) / α
  have hr : 0 < r := by unfold r; positivity
  have hb (v : Velocity) : bracket v ≤ r * exp (bracket v ^ 2 / r) := by
    have h₁ : bracket v ≤ bracket v ^ 2 := by nlinarith [bracket_ge_one v]
    exact h₁.trans ((div_le_iff₀' hr).mp (by linarith only [add_one_le_exp (bracket v ^ 2 / r)]))
  have hbk (v : Velocity) : bracket v ^ k ≤ r ^ k * exp (α / 2 * bracket v ^ 2) := by
    refine (pow_le_pow_left₀ (bracket_pos v).le (hb v) k).trans ?_
    rw [mul_pow,← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg hr.le _)
    rw [← mul_div_assoc,div_le_iff₀ hr]
    unfold r
    field_simp
    linarith only [sq_nonneg (bracket v)]
  have hc := (power_smooth k).continuous
  have hG : Continuous (fun v : Velocity => A * exp (-α * ‖v‖ ^ 2)) := by fun_prop
  refine ((gaussian_integrable_velocity (half_pos hα)).const_mul
    (r ^ k * ‖A‖ * exp (α / 2))).mono'
    (hc.mul hG).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_pos (bracket_pos _) _).le,
    Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right (hbk v) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add,mul_assoc (r ^ k * ‖A‖),← exp_add,bracket_sq]
  ring_nf

theorem integrable_of_upper {g : Velocity → ℝ} (k : ℕ) (hg : Continuous g)
    (hn : ∀ v, 0 ≤ g v) (hα : 0 < α) (hu : ∀ v, g v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    Integrable (fun v => bracket v ^ k * g v) := by
  refine (gaussian_power k A hα).mono'
    ((power_smooth k).continuous.mul hg).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (pow_pos (bracket_pos v) k).le (hn v))]
  exact mul_le_mul_of_nonneg_left (hu v) (pow_pos (bracket_pos v) _).le

theorem weight_of_upper {g : Velocity → ℝ} (hg : Continuous g) (hn : ∀ v, 0 ≤ g v)
    (hA : 0 < A) (hα : 0 < α) (hu : ∀ v, g v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    FluxWeight g (A * exp (α / 3) / (α / 3)) (2 * (α / 3)) := by
  refine FluxWeight.of_gaussian hg.aestronglyMeasurable hA.le (by positivity) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (hn v),show 3 * (α / 3) = α by ring]
  exact hu v

end FengWangKac.MomentGrowth
