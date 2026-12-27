import FengWangKac.BoltzmannExponentialWeight
import FengWangKac.BoltzmannAdditiveSwap

/-! # Linear and quadratic terms in the logarithm of the product tilt -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def curvature (a A : ℝ) := 32/a^2 * A

theorem weight_taylor (ha : 0 < a) (hb : 0 ≤ b) (ht : |t| ≤ a/2) :
    exp (t*b) ≤ 1 + t*b + (t^2*(32/a^2))*exp (a*b) := by
  refine (Sharp.error_exp_taylor _).trans (add_le_add le_rfl ?_)
  calc
    _ = 2*t^2 * (b^2 * exp |t*b|) := by ring
    _ ≤ 2*t^2 * (16/a^2 * exp (a*b)) :=
      mul_le_mul_of_nonneg_left (weight_square ha hb ht) (by positivity)
    _ = _ := by ring

theorem ExpWeight.tilt_bound (h : ExpWeight μ g a A) (ht : |t| ≤ a/2) :
    (∫ x, exp (t*g x) ∂μ) ≤ exp (t * (∫ x, g x ∂μ) + t^2 * curvature a A) := by
  have hs := h.tilt_finite ((le_abs_self t).trans (ht.trans (half_le_self h.pos.le)))
  have hu := (integrable_const (μ := μ) (1:ℝ)).add (h.integrable.const_mul t)
  have hv := h.finite.const_mul (t^2*(32/a^2))
  refine (integral_mono hs (hu.add hv) (fun x => weight_taylor h.pos (h.nonneg x) ht)).trans ?_
  rw [integral_add' hu hv,integral_add' (integrable_const _) (h.integrable.const_mul _),
    integral_const_mul,integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  refine le_trans ?_ (add_one_le_exp _)
  unfold curvature
  linarith only [mul_le_mul_of_nonneg_left h.moment (show 0 ≤ t^2*(32/a^2) by positivity)]

theorem sign_abs (i : Fin n) (x : Mask n) : |sign i x| = 1 := by
  rcases (char_sign i).values x with he|he <;> simp [he]

omit [MeasurableSpace α] in
theorem tiltExp_eq (g : α → ℝ) (b : ℝ) (x : Mask n) (X : Fin n → α) :
    tiltExp g b x X = ∏ i, exp ((b*spin x*sign i x)*g (X i)) := by
  rw [tiltExp,weighted,mul_sum,← exp_sum]
  congr 1
  exact sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring

theorem tilt_sum (x : Mask n) (b m D : ℝ) :
    (∑ i, (b*spin x*sign i x*m + (b*spin x*sign i x)^2*D)) =
      (b*m + n*b^2*D)*spin x ^ 2 := by
  simp only [sum_add_distrib,← sum_mul,← mul_sum,mul_pow,sign_sq,mul_one,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold spin
  ring

end FengWangKac.Boltzmann.Sums
