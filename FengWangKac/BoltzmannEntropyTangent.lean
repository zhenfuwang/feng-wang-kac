import FengWangKac.BoltzmannEntropyCost

/-! # Quadratic control of the entropy increment at a positive base point -/

noncomputable section
open Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {x y : ℝ}

def primitive (x : ℝ) := x * log x - x

theorem ell_primitive (hx : 0 ≤ x) (hy : 0 < y) :
    primitive x - primitive y - (x-y)*log y = ell x y := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp only [primitive,ell,zero_mul]
    ring
  rw [primitive,primitive,ell,log_div h.ne' hy.ne']
  ring

theorem ell_quadratic (hx : 0 ≤ x) (hy : 0 < y) :
    ell x y ≤ (x-y)^2 / y := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [ell,zero_mul,sub_self,zero_add,zero_sub,neg_sq,sq,mul_div_cancel_right₀ _ hy.ne']
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hy)) h.le
  have he : x * (x/y - 1) - x + y = (x-y)^2/y := by field_simp; ring
  rw [← he,ell]
  linarith only [hh]

theorem primitive_error {d : ℝ} (hd : 0 < d)
    (h : x = 0 ∧ y = 0 ∨ 0 ≤ x ∧ d ≤ y) :
    |primitive x - primitive y - (x-y)*log y| ≤ d⁻¹ * (x-y)^2 := by
  rcases h with ⟨rfl,rfl⟩|⟨hx,hy⟩
  · simp
  have hp := hd.trans_le hy
  rw [ell_primitive hx hp,abs_of_nonneg (ell_nonneg hx hp),← div_eq_inv_mul]
  exact (ell_quadratic hx hp).trans (div_le_div_of_nonneg_left (sq_nonneg _) hd hy)

end FengWangKac.Boltzmann
