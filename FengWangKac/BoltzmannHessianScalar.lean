import FengWangKac.BoltzmannHSEhSupport

/-! # A sharp square remainder for the scalar supporting inequality -/

noncomputable section
open Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ} {H K : Hess} {e u d : Axes} {q k l : coeff} {i j : Fin 3}

theorem weighted_power (hp : 1 < p) (hp' : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p * b^(p-1) * a ≤ (2-p) * a^p + 2*(p-1) * (a^(p/2) * b^(p/2)) := by
  have h₀ : 0 < p := by linarith
  have h₁ : 0 ≤ (2-p)/p := div_nonneg (by linarith) h₀.le
  have h₂ : 0 ≤ 2*(p-1)/p := div_nonneg (by linarith) h₀.le
  have h := Real.geom_mean_le_arith_mean2_weighted h₁ h₂
    (Real.rpow_nonneg ha p)
    (mul_nonneg (Real.rpow_nonneg ha (p/2)) (Real.rpow_nonneg hb (p/2))) (by field_simp; ring)
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul ha, ← Real.rpow_mul ha, ← Real.rpow_mul hb,
    ← mul_assoc, ← Real.rpow_add' ha (by field_simp; linarith),
    show p*((2-p)/p) + p/2*(2*(p-1)/p) = 1 by field_simp; ring,
    show p/2*(2*(p-1)/p) = p-1 by field_simp,
    Real.rpow_one] at h
  have hh := mul_le_mul_of_nonneg_left h h₀.le
  rw [mul_add,← mul_assoc p ((2-p)/p),← mul_assoc p (2*(p-1)/p),
    mul_div_cancel₀ _ h₀.ne', mul_div_cancel₀ _ h₀.ne'] at hh
  exact le_trans (le_of_eq (by ring)) hh

theorem scalar_cost (hp : 1 < p) (hp' : p ≤ 2) (hb : 0 ≤ b) (t : ℝ) :
    (p-1) * ((max t 0)^(p/2)-b^(p/2))^2 ≤ (max t 0)^p - term p b t := by
  have ht := le_max_right t 0
  have hc := (mul_le_mul_of_nonneg_left (le_max_left t 0)
    (mul_nonneg (one_pos.trans hp).le (Real.rpow_nonneg hb (p-1)))).trans
      (weighted_power hp hp' ht hb)
  have ha (x : ℝ) (hx : 0 ≤ x) : (x^(p/2))^2 = x^p := by
    rw [← Real.rpow_mul_natCast hx, show p/2 * ((2:ℕ):ℝ) = p by norm_num]
  rw [sub_sq,ha _ ht,ha _ hb,term]
  linarith only [hc]

end FengWangKac.Boltzmann.Fisher.Hessian
