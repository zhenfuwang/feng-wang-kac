import FengWangKac.BoltzmannRegionTail

/-! # A truncation scale valid for every positive sample size -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

def powerLevel (n : ℕ) (p : ℝ) := (n:ℝ) ^ ((1/2)/(p-1))
def tailPower (p : ℝ) := 1 - 1/(p-1)
def tailConstant (p : ℝ) := (2 / tailPower p) ^ (2 / tailPower p)

theorem powerLevel_pos (hn : 0 < n) (p : ℝ) : 0 < powerLevel n p := by
  unfold powerLevel; positivity

theorem tailPower_pos (hp : 2 < p) : 0 < tailPower p := by
  unfold tailPower
  rw [sub_pos,div_lt_iff₀ (by linarith : 0 < p-1)]
  linarith

theorem powerLevel_rate (hp : 2 < p) (n : ℕ) : powerLevel n p ^ (p-1) = √n := by
  rw [powerLevel,← Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _
    (by linarith : p-1 ≠ 0),Real.sqrt_eq_rpow]

theorem powerLevel_sq (n : ℕ) :
    powerLevel n p ^ 2 = (n:ℝ) ^ (1/(p-1)) := by
  have he : ((1/2)/(p-1))*(↑(2:ℕ) : ℝ) = 1/(p-1) := by push_cast; ring
  rw [powerLevel,← Real.rpow_mul_natCast (Nat.cast_nonneg _),he]

theorem powerLevel_le (hp : 2 < p) (hn : 0 < n) : powerLevel n p ^ 2 ≤ n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [powerLevel_sq]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh
    (show 1/(p-1) ≤ 1 by linarith only [show 0 < 1-1/(p-1) from tailPower_pos hp])

theorem polynomial_exp (hx : 0 < a) (hq : 0 < q) :
    a ^ q * exp (-a) ≤ q^q := by
  have he : a/q ≤ exp (a/q) := by linarith only [add_one_le_exp (a/q)]
  have hh := Real.rpow_le_rpow (div_nonneg hx.le hq.le) he hq.le
  rw [Real.div_rpow hx.le hq.le,← Real.exp_mul,div_mul_cancel₀ _ hq.ne',
    div_le_iff₀ (by positivity)] at hh
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (q^q)]
  exact hh

theorem tail_constant (hp : 2 < p) (hn : 0 < n) :
    (n:ℝ)^2 * exp (-(n:ℝ)/powerLevel n p ^ 2) ≤ tailConstant p := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd := tailPower_pos hp
  have he : (n:ℝ)/powerLevel n p ^ 2 = (n:ℝ) ^ tailPower p := by
    rw [tailPower,Real.rpow_sub hn',Real.rpow_one,powerLevel_sq]
  have hh := polynomial_exp (Real.rpow_pos_of_pos hn' (tailPower p))
    (show 0 < 2/tailPower p by positivity)
  rw [← Real.rpow_mul hn'.le,mul_div_cancel₀ 2 hd.ne',Real.rpow_two] at hh
  rw [neg_div,he]
  exact hh

end FengWangKac.Boltzmann.Sums
