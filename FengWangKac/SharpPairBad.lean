import FengWangKac.SharpPairRow

/-!
# Size of exceptional labels and their one-label costs
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

namespace Data

omit [IsProbabilityMeasure μ] in
theorem one_nonneg (h : Data μ a b m A θ) (x : α) : 0 ≤ Λ (a x) 1 :=
  lambda_pos_ref (h.nonneg_a x) one_pos

theorem bad_mass (h : Data μ a b m A θ) :
    m * μ.real (bad a) + m * (∫ x in bad a, a x ∂μ) ≤ 18*A := by
  have hh : (∫ x in bad a, 1 + a x ∂μ) ≤ ∫ x, 18 * Λ (a x) 1 ∂μ := by
    refine (setIntegral_mono_on ((integrable_const _).add h.int_a).integrableOn
      (h.int_one.const_mul 18).integrableOn h.meas_bad
      (fun x hx => exceptional (h.nonneg_a x) hx)).trans ?_
    exact setIntegral_le_integral (h.int_one.const_mul 18)
      (ae_of_all _ fun x => mul_nonneg (by norm_num) (h.one_nonneg x))
  rw [integral_add (integrable_const _) h.int_a.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h.count.le,h.one]

theorem bad_measure (h : Data μ a b m A θ) :
    m * μ.real (bad a) ≤ 18*A := by
  have hnn := integral_nonneg_of_ae (μ := μ.restrict (bad a)) (ae_of_all _ h.nonneg_a)
  exact (le_add_of_nonneg_right (mul_nonneg h.count.le hnn)).trans h.bad_mass

theorem bad_integral (h : Data μ a b m A θ) :
    m * (∫ x in bad a, a x ∂μ) ≤ 18*A :=
  (le_add_of_nonneg_left (mul_nonneg h.count.le measureReal_nonneg)).trans h.bad_mass

theorem bad_row (h : Data μ a b m A θ) :
    m^2 * (∫ z in bad a ×ˢ univ, row a b z ∂μ.prod μ) ≤ 36*A^2 := by
  have h₀ := mul_nonneg h.count.le (measureReal_nonneg (μ := μ) (s := bad a))
  have h₁ : 1 ≤ 18*A := by linarith only [h.budget]
  have ht := (Real.rpow_le_rpow h₀ h.bad_measure h.exponent.1.le).trans
    (Real.rpow_le_self_of_one_le h₁ (by linarith [h.exponent.2]))
  have hm := mul_le_mul_of_nonneg_left (add_le_add h.bad_measure ht) h.positive.le
  linarith only [h.rows _ h.meas_bad,hm]

theorem bad_product (h : Data μ a b m A θ) :
    m^2 * (∫ z in bad a ×ˢ univ, a z.1 * Λ (a z.2) 1 ∂μ.prod μ) ≤ 18*A^2 := by
  rw [setIntegral_prod_mul a (fun y => Λ (a y) 1), setIntegral_univ]
  have hh := mul_le_mul h.bad_integral h.one
    (mul_nonneg h.count.le (integral_nonneg h.one_nonneg)) (by linarith [h.budget])
  linarith only [hh]

end Data
end FengWangKac.Sharp.Pair
