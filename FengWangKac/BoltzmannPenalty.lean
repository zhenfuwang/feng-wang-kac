import FengWangKac.BoltzmannRootGap

/-! # Conversion from a fractional information gain to a particle rate -/

noncomputable section
open Real

namespace FengWangKac.Boltzmann

variable {s H N : ℝ}

def kappa (s : ℝ) := s / (1-s)

theorem kappa_pos (hs : 0 < s) (hs' : s < 1) : 0 < kappa s :=
  div_pos hs (sub_pos.mpr hs')

theorem kappa_le (hs : 0 < s) (hs' : 2*s ≤ 1) : kappa s ≤ 1 := by
  rw [kappa,div_le_iff₀ (by linarith : 0 < 1-s)]
  linarith

theorem information_power (hs : 0 < s) (hs' : s < 1) (hH : 0 ≤ H) (hn : 0 < N) :
    (6*H/N) ^ s ≤ 6 * (H + N ^ (-kappa s)) := by
  have hm := sub_pos.mpr hs'
  have h₁ := Real.geom_mean_le_arith_mean2_weighted hs.le hm.le hH
    (show 0 ≤ N ^ (-kappa s) by positivity) (by ring)
  rw [← Real.rpow_mul hn.le,show -kappa s * (1-s) = -s by
    rw [kappa,neg_mul,div_mul_cancel₀ _ hm.ne'],Real.rpow_neg hn.le,
    ← div_eq_mul_inv,← Real.div_rpow hH hn.le] at h₁
  have h₂ : (H/N)^s ≤ H + N ^ (-kappa s) := h₁.trans (add_le_add
    (mul_le_of_le_one_left hH hs'.le)
    (mul_le_of_le_one_left (by positivity) (by linarith)))
  have h₃ : (6:ℝ)^s ≤ 6 := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 6) hs'.le).trans_eq (Real.rpow_one _)
  rw [mul_div_assoc,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) (by positivity)]
  exact mul_le_mul h₃ h₂ (by positivity) (by norm_num)

theorem information_sqrt (hs : 0 < s) (hs' : 2*s ≤ 1) (hH : 0 ≤ H) (hn : 1 ≤ N) :
    √(6*H/N) ≤ 6 * (H + N ^ (-kappa s)) := by
  rw [Real.sqrt_eq_rpow]
  apply (information_power (by norm_num : (0:ℝ) < 1/2) (by norm_num) hH
    (zero_lt_one.trans_le hn)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add le_rfl
  apply Real.rpow_le_rpow_of_exponent_le hn
  rw [show kappa (1/2) = 1 by norm_num [kappa]]
  exact neg_le_neg (kappa_le hs hs')

end FengWangKac.Boltzmann
