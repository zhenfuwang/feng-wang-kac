import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor estimate for a normalized product of independent ratios

Rescale the centered product by the expected size of the fluctuation.
After adding one label its normalized deviation changes from z to
z + t q x. Here x is the centered deviation of the new label in its own
units, t is the inverse square root of the particle number and q is
the preceding product. The linear term will have mean zero.
-/

noncomputable section
open Real Finset

namespace FengWangKac.Sharp

variable {p : ℕ} {t z q : ℝ}

private theorem product_power_term (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : |q| ≤ 1 + |z|)
    (x : ℝ) {j : ℕ} (hj : 2 ≤ j) (hp : j ≤ p) :
    (t*q*x)^j * z^(p-j) * p.choose j ≤
      (1 + |z|)^p * t^2 * (1+|x|)^p * p.choose j := by
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul,abs_pow,abs_pow,abs_mul,abs_mul,abs_of_nonneg ht,mul_pow,mul_pow]
  have h₁ := pow_le_pow_of_le_one ht ht' hj
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hq j
  have h₃ := (pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left zero_le_one) j).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x)) hp)
  have h₄ := pow_le_pow_left₀ (abs_nonneg z) (le_add_of_nonneg_left zero_le_one) (p-j)
  refine (mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    h₃ (by positivity) (by positivity)) h₄ (by positivity) (by positivity)).trans_eq ?_
  rw [show (1+|z|)^p = (1+|z|)^j * (1+|z|)^(p-j) by rw [← pow_add,Nat.add_sub_of_le hp]]
  ring

private theorem product_taylor_raw (hp : 0 < p) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : |q| ≤ 1 + |z|) :
    ∃ a : ℝ, ∀ x : ℝ, (z + t*q*x)^p ≤ z^p + a*x +
      (1 + |z|)^p * t^2 * (1+|x|)^p * ∑ j ∈ range (p-1), (p.choose (j+2) : ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨t*q*z^m*(m+1),?_⟩
  intro x
  rw [add_comm z,add_pow,sum_range_succ',sum_range_succ']
  simp only [Nat.add_one_sub_one,Nat.choose_zero_right,Nat.cast_zero,zero_add,
    pow_zero,mul_one,one_mul,Nat.sub_zero,Nat.choose_one_right,pow_one,Nat.cast_succ]
  rw [mul_sum]
  have hr := sum_le_sum (s := range m) (fun j hj =>
    product_power_term ht ht' hq (p := m+1) (j := j+2) x (by omega)
      (by have := mem_range.mp hj; omega))
  linarith! only [hr]

def productTaylorScale (p : ℕ) : ℝ :=
  (2^(p-1))^2 * ∑ j ∈ range (p-1), (p.choose (j+2) : ℝ)

theorem productTaylorScale_nonneg (p : ℕ) : 0 ≤ productTaylorScale p := by
  unfold productTaylorScale
  positivity

theorem product_taylor (hp : 0 < p) (he : Even p) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : |q| ≤ 1 + |z|) :
    ∃ a : ℝ, ∀ x : ℝ, 1 + (z + t*q*x)^p ≤
      (1+z^p) + a*x + ((1+z^p) * productTaylorScale p * t^2) * (1+x^p) := by
  obtain ⟨a,ha⟩ := product_taylor_raw hp ht ht' hq
  refine ⟨a,fun x => ?_⟩
  have hw (x : ℝ) : (1+|x|)^p ≤ 2^(p-1) * (1+x^p) := by
    simpa only [one_pow,he.pow_abs] using add_pow_le zero_le_one (abs_nonneg x) p
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (hw z) (sq_nonneg t)) (hw x)
    (by positivity) (mul_nonneg (le_trans (by positivity) (hw z)) (sq_nonneg t)))
    (show 0 ≤ ∑ j ∈ range (p-1), (p.choose (j+2) : ℝ) by positivity)
  unfold productTaylorScale
  linarith only [ha x,hb]

end FengWangKac.Sharp
