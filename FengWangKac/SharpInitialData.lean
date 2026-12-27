import FengWangKac.Initial
import FengWangKac.Flux

/-! # Data bounds without prescribed entropy or Fisher information -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}

structure BasicData (L J : ℝ) (f : Velocity → ℝ) : Prop where
  pos : ∀ v, 0 < f v
  mass : (∫ v, f v) = 1
  momentum : (∫ v, f v • v) = 0
  energy : (∫ v, ‖v‖^2 * f v) = 3
  gaussian : ∀ v, f v ≤ L * exp (-‖v‖^2/L)
  log_diff : Differentiable ℝ (logDensity f)
  gradient_bound : ∀ v, ‖logGradient f v‖ ≤ J * bracket v

structure ClassicalData (L J K : ℝ) (f : Velocity → ℝ) : Prop extends BasicData L J f where
  gradient_diff : Differentiable ℝ (logGradient f)
  hessian_bound : ∀ v, ‖logHessian f v‖ ≤ K * bracket v^2

namespace BasicData

theorem continuous (h : BasicData L J f) : Continuous f := by
  have he : f = fun x => exp (logDensity f x) := funext fun x => (exp_log (h.pos x)).symm
  rw [he]
  exact Real.continuous_exp.comp h.log_diff.continuous

theorem integrable (h : BasicData L J f) : Integrable f :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem int_bracket (h : BasicData L J f) :
    Integrable (fun v => bracket v^2 * f v) ∧ (∫ v, bracket v^2 * f v) = 4 := by
  have hi := Integrable.of_integral_ne_zero (h.energy.trans_ne (by norm_num))
  simp only [bracket_sq,add_mul,one_mul]
  exact ⟨h.integrable.add'' hi,by rw [integral_add h.integrable hi,h.mass,h.energy]; norm_num⟩

theorem momentum_int (h : BasicData L J f) : Integrable (fun v => f v • v) := by
  refine h.int_bracket.1.mono' (h.continuous.smul continuous_id).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_smul,Real.norm_of_nonneg (h.pos v).le,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_le_bracket v).trans (le_self_pow₀ (bracket_ge_one v) (by decide))) (h.pos v).le

theorem entropy_int (h : BasicData L J f) (hJ : 0 < J) :
    Integrable (fun v => f v * log (f v)) := by
  have hc : Continuous (fun v => f v * log (f v)) := h.continuous.mul h.log_diff.continuous
  refine ((h.integrable.const_mul |log (f 0)|).add''
    (h.int_bracket.1.const_mul (2*J))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with v
  have he := logDensity_sub_le hJ.le h.log_diff h.gradient_bound v 0
  have he' := logDensity_sub_le hJ.le h.log_diff h.gradient_bound 0 v
  rw [norm_mul,Real.norm_of_nonneg (h.pos v).le,Real.norm_eq_abs,mul_comm (f v),
    ← mul_assoc,← add_mul,bracket_sq]
  apply mul_le_mul_of_nonneg_right _ (h.pos v).le
  rw [abs_le]
  rw [norm_zero] at he he'
  constructor <;> linarith only [he,he',le_abs_self (log (f 0)),neg_le_abs (log (f 0))]

theorem fisher (h : BasicData L J f) (hd : Continuous (logGradient f)) :
    Integrable (fun v => ‖logGradient f v‖^2 * f v) ∧
      (∫ v, ‖logGradient f v‖^2 * f v) ≤ 4 * J^2 := by
  have he (v) : ‖logGradient f v‖^2 * f v ≤ J^2 * (bracket v^2 * f v) := by
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (h.gradient_bound v) 2) (h.pos v).le
  have hi := h.int_bracket.1.const_mul (J^2)
  have hj : Integrable (fun v => ‖logGradient f v‖^2 * f v) := by
    refine hi.mono' ((hd.norm.pow 2).mul h.continuous).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h.pos v).le)]
    exact he v
  refine ⟨hj,(integral_mono hj hi he).trans_eq ?_⟩
  rw [integral_const_mul,h.int_bracket.2,mul_comm]

end BasicData

theorem ClassicalData.initial (h : ClassicalData L J K f) (hL : 0 < L)
    (hJ : 0 < J) (hK : 0 < K) :
    ∃ a : InitialBounds, a.L₀ = L ∧ a.L₁ = J ∧ a.L₂ = K ∧ InitialDensity a f :=
  ⟨⟨_,_,L,J,K,hL,hJ,hK⟩,rfl,rfl,rfl,h.continuous,fun v => (h.pos v).le,h.mass,
    h.momentum_int,h.momentum,h.energy,h.entropy_int hJ,rfl,(h.fisher h.gradient_diff.continuous).1,
    rfl,h.gaussian,h.log_diff,h.gradient_diff,h.gradient_bound,h.hessian_bound⟩

end FengWangKac.Sharp
