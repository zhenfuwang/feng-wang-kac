import FengWangKac.BoltzmannLinearVariance
import FengWangKac.SharpSmoothErrorMoment

/-! # Moment bounds obtained from one exponential moment -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

structure ExpWeight (μ : Measure α) (g : α → ℝ) (a A : ℝ) : Prop where
  pos : 0 < a
  nonneg : ∀ x, 0 ≤ g x
  measurable : Measurable g
  finite : Integrable (fun x => exp (a*g x)) μ
  moment : (∫ x, exp (a*g x) ∂μ) ≤ A

theorem ExpWeight.bound_nonneg (h : ExpWeight μ g a A) : 0 ≤ A :=
  (integral_nonneg fun _ => (exp_pos _).le).trans h.moment

theorem ExpWeight.integrable (h : ExpWeight μ g a A) : Integrable g μ := by
  refine (h.finite.div_const a).mono' h.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (h.nonneg x),le_div_iff₀ h.pos,mul_comm]
  linarith only [add_one_le_exp (a*g x)]

theorem ExpWeight.mean (h : ExpWeight μ g a A) : (∫ x, g x ∂μ) ≤ A/a := by
  rw [le_div_iff₀ h.pos,mul_comm,← integral_const_mul]
  refine (integral_mono (h.integrable.const_mul a) h.finite (fun x => ?_)).trans h.moment
  change a*g x ≤ exp (a*g x)
  linarith only [add_one_le_exp (a*g x)]

theorem ExpWeight.tilt_finite (h : ExpWeight μ g a A) (ht : t ≤ a) :
    Integrable (fun x => exp (t*g x)) μ := by
  exact h.finite.mono' (measurable_const.mul h.measurable).exp.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (exp_pos _).le).le.trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (h.nonneg x))))

theorem weight_square (ha : 0 < a) (hb : 0 ≤ b) (ht : |t| ≤ a/2) :
    b^2 * exp |t*b| ≤ 16/a^2 * exp (a*b) := by
  have hs : a*b/4 ≤ exp (a*b/4) := by linarith only [add_one_le_exp (a*b/4)]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
    (exp_pos |t*b|).le
  have hh : exp (a*b/4)^2 * exp |t*b| ≤ exp (a*b) := by
    rw [sq,← exp_add,← exp_add,exp_le_exp,abs_mul,abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_right ht hb]
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos ha 2)]
  linarith only [he,hh]

theorem ExpWeight.memLp (h : ExpWeight μ g a A) : MemLp g 2 μ := by
  refine (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).mpr
    ((h.finite.const_mul (16/a^2)).mono' (h.measurable.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa using weight_square h.pos (h.nonneg x) (t := 0) (by rw [abs_zero]; exact half_pos h.pos |>.le)

end FengWangKac.Boltzmann.Sums
