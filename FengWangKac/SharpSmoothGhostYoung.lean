import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing a sublinear likelihood into an even moment

An integer larger than the conjugate exponent suffices. The estimate
will be used before integration, while all signs range over a finite set.
-/

noncomputable section
open Real
namespace FengWangKac.Sharp.Ghost

variable {x y z a : ℝ} {r : ℕ}

theorem choose_order (ha : a < 1) :
    ∃ r : ℕ, 0 < r ∧ a + (r:ℝ)⁻¹ ≤ 1 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1-a)⁻¹
  have h := sub_pos.mpr ha
  have hr' := (inv_pos.mpr h).trans hr
  refine ⟨r,by exact_mod_cast hr',?_⟩
  have hx := one_div_le_one_div_of_le (inv_pos.mpr h) hr.le
  rw [one_div,one_div,inv_inv] at hx
  linarith

theorem absorb (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hr : 0 < r) (h : a + (r:ℝ)⁻¹ ≤ 1) :
    x^a * y ≤ x + 1 + y^r := by
  let A := x + 1 + y^r
  have hA : 1 ≤ A := by unfold A; linarith only [hx,pow_nonneg hy r]
  have hx' : x ≤ A := by unfold A; linarith only [pow_nonneg hy r]
  have hy' : y ≤ A ^ (r:ℝ)⁻¹ := by
    have h₁ : y ^ (r:ℝ) ≤ A := by
      rw [Real.rpow_natCast]
      exact le_add_of_nonneg_left (by positivity)
    have h₂ := Real.rpow_le_rpow (by positivity) h₁ (by positivity : 0 ≤ (r:ℝ)⁻¹)
    rwa [Real.rpow_rpow_inv hy (by positivity)] at h₂
  have hA' := zero_lt_one.trans_le hA
  refine (mul_le_mul (Real.rpow_le_rpow hx hx' ha) hy' hy (by positivity)).trans ?_
  rw [← Real.rpow_add hA']
  exact Real.rpow_le_self_of_one_le hA h

theorem absorb_scaled (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) (ha : 0 ≤ a)
    (hr : 0 < r) (h : a + (r:ℝ)⁻¹ ≤ 1) :
    x^a * y ≤ (x + 1) * z + (y^r / z^r) * z := by
  rw [← add_mul,← div_pow,← div_le_iff₀ hz,mul_div_assoc]
  exact absorb hx (div_nonneg hy hz.le) ha hr h

end FengWangKac.Sharp.Ghost
