import FengWangKac.ShortHeatEquation

/-!
# Pointwise dominated Fisher information for the heat flow

Testing the square against an arbitrary vector and then choosing the
logarithmic gradient gives a common Gaussian majorant for the Fisher
density and the derivatives. Its constant may depend on the lower
endpoint of the time interval.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ShortHeat

variable {s a T α : ℝ} {g : Velocity → ℝ}

theorem Admissible.linear_bound (h : Admissible α g) (ha : 0 < a) (hs : a ≤ s)
    (x p : Velocity) :
    2 * ⟪p,gradient (flow g s) x⟫_ℝ - ‖p‖^2 * flow g s x ≤ factor a * flow g (2*s) x := by
  have hs' := ha.trans_le hs
  have hi := conv_integrable h.integrable hs' (jet_diff s).continuous.measurable (jet_major hs') x
  have h₀ := flow_integrable h.integrable hs' x
  have h₁ := flow_integrable h.integrable (mul_pos zero_lt_two hs') x
  have he : ⟪p,gradient (flow g s) x⟫_ℝ =
      ∫ y, (innerSL ℝ p) (g y • jet s (x-y)) := by
    rw [flow_gradient h.integrable hs']
    exact ((innerSL ℝ p).integral_comp_comm hi).symm
  rw [he,flow,flow,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (((innerSL ℝ p).integrable_comp hi).const_mul _) (h₀.const_mul _)]
  refine integral_mono_ae ((((innerSL ℝ p).integrable_comp hi).const_mul _).sub (h₀.const_mul _))
    (h₁.const_mul _) ?_
  filter_upwards [h.bounds] with y hy
  let z := x-y
  have hu : 2 * ⟪p,score s z⟫_ℝ - ‖p‖^2 ≤ 1 + 3/(2*s) + ‖score s z‖^2 := by
    have h₂ := sq_nonneg ‖p - score s z‖
    rw [norm_sub_sq_real] at h₂
    linarith only [h₂,show 0 < 3/(2*s) by positivity]
  have ht := (mul_le_mul_of_nonneg_left hu (kernel_pos hs' z).le).trans (major_le ha hs z)
  rw [innerSL_apply,jet,real_inner_smul_right,real_inner_smul_right]
  change 2 * (g y * (kernel s z * ⟪p,score s z⟫_ℝ)) - ‖p‖^2 * (kernel s z * g y) ≤
    factor a * (kernel (2*s) z * g y)
  linarith only [mul_le_mul_of_nonneg_right ht hy.1]

theorem Admissible.fisher_bound (h : Admissible α g) (ha : 0 < a) (hs : a ≤ s)
    (x : Velocity) : fisher g s x ≤ factor a * flow g (2*s) x := by
  have hp := h.flow_pos (ha.trans_le hs) x
  refine le_trans (le_of_eq ?_)
    (h.linear_bound ha hs x ((flow g s x)⁻¹ • gradient (flow g s) x))
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hp.le), fisher]
  field_simp
  ring

def envelope (a α T : ℝ) (x : Velocity) :=
  (factor a * spread) * exp (-decay α (2*T) * ‖x‖^2)

theorem envelope_pos (ha : 0 < a) (α T : ℝ) (x : Velocity) : 0 < envelope a α T x :=
  mul_pos (mul_pos (factor_pos ha) spread_pos) (exp_pos _)

structure Bounds (g : Velocity → ℝ) (s : ℝ) (x : Velocity) (M : ℝ) : Prop where
  value : ‖flow g s x‖ ≤ M
  grad : ‖gradient (flow g s) x‖ ≤ M
  hess : ‖fderiv ℝ (gradient (flow g s)) x‖ ≤ M
  time : ‖velocityDivergence (gradient (flow g s)) x‖ ≤ M
  info : fisher g s x ≤ M

theorem Admissible.estimates (h : Admissible α g) (hα : 0 < α) (ha : 0 < a)
    (hs : s ∈ Icc a T) (x : Velocity) : Bounds g s x (envelope a α T x) := by
  have hs' := ha.trans_le hs.1
  have hb : factor a * flow g (2*s) x ≤ envelope a α T x := by
    unfold envelope
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h.flow_upper hα (mul_pos zero_lt_two hs') (mul_le_mul_of_nonneg_left hs.2 zero_lt_two.le) x)
      (factor_pos ha).le
  refine ⟨?_,?_,?_,?_,(h.fisher_bound ha hs.1 x).trans hb⟩
  · rw [flow_eq_conv]
    exact (conv_bound h ha hs.1 (kernel_major hs') x).trans hb
  · rw [flow_gradient h.integrable hs']
    exact (conv_bound h ha hs.1 (jet_major hs') x).trans hb
  · rw [flow_gradient h.integrable hs', (conv_space h.integrable hs' (jet_diff s)
      (jet_major hs') (jet_derivative_major hs') x).fderiv]
    exact (conv_bound h ha hs.1 (jet_derivative_major hs') x).trans hb
  · rw [laplace_eq_conv h.integrable hs']
    exact (conv_bound h ha hs.1 (rate_major hs') x).trans hb

end FengWangKac.ShortHeat
