import FengWangKac.BoltzmannContinuationMoments

/-! # Rational energy weights for moment estimates uniform in time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


/-- At time remaining s the high-energy test is damped on the scale x².
Its terminal value is the polynomial x^(n+6). -/
def shape (n : ℕ) (s x : ℝ) := x ^ (n + 10) / (x ^ 2 + s) ^ 2

theorem shape_pos (hs : 0 ≤ s) (hx : 0 < x) (n : ℕ) : 0 < shape n s x := by
  unfold shape
  positivity

theorem shape_zero (hx : 0 < x) (n : ℕ) : shape n 0 x = x ^ (n + 6) := by
  rw [shape, add_zero, show n + 10 = n + 6 + 4 by omega, pow_add]
  field_simp

theorem shape_upper (hs : 0 ≤ s) (hx : 0 < x) (n : ℕ) :
    shape n s x ≤ x ^ (n + 6) := by
  rw [← shape_zero hx]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left hs _) _)

theorem shape_time (hs : 0 ≤ s) (hx : 1 ≤ x) (n : ℕ) :
    shape n s x ≤ x ^ (n + 10) / (1 + s) ^ 2 := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (one_le_pow₀ hx) _) _)

theorem shape_normalized (s x : ℝ) (n : ℕ) :
    shape n s x = x ^ (n + 6) * (x ^ 2 / (x ^ 2 + s)) ^ 2 := by
  rw [shape, show n + 10 = n + 6 + 4 by omega, pow_add, div_pow]
  ring

theorem shape_ratio (hs : 0 ≤ s) (hx : 0 < x) (hy : 0 < y) (h : y ≤ x)
    {k : ℕ} (hk : k ≤ n + 6) :
    shape n s y * x ^ k ≤ shape n s x * y ^ k := by
  have hq : y ^ 2 / (y ^ 2 + s) ≤ x ^ 2 / (x ^ 2 + s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le h 2) hs]
  have he := mul_le_mul (pow_le_pow_left₀ hy.le h (n + 6 - k))
    (pow_le_pow_left₀ (by positivity) hq 2) (by positivity) (by positivity)
  rw [shape_normalized s y, shape_normalized s x]
  conv_lhs => lhs; lhs; rw [← Nat.sub_add_cancel hk, pow_add]
  conv_rhs => lhs; lhs; rw [← Nat.sub_add_cancel hk, pow_add]
  linarith only [mul_le_mul_of_nonneg_right he
    (show 0 ≤ x ^ k * y ^ k by positivity)]

theorem shape_double (hs : 0 ≤ s) (hx : 0 < x) (n : ℕ) :
    shape n s (2 * x) ≤ 2 ^ (n + 10) * shape n s x := by
  rw [shape, shape, mul_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem shape_middle (hs : 0 ≤ s) (hx : 0 < x) (hy : 0 < y) (hle : 4 * y ≤ x)
    (n : ℕ) : 2 * shape n s ((x + y) / 2) ≤ (3 / 4) * shape n s x := by
  have hz : 0 < (x + y) / 2 := by positivity
  have hr := shape_ratio (n := n) hs hx hz (by linarith) (by omega : 4 ≤ n + 6)
  have hu := pow_le_pow_left₀ hz.le (show (x + y) / 2 ≤ 3 / 4 * x by linarith) 4
  apply le_of_mul_le_mul_right _ (show 0 < x ^ 4 by positivity)
  linarith only [hr, mul_le_mul_of_nonneg_left hu (shape_pos hs hx n).le,
    mul_nonneg (shape_pos hs hx n).le (show 0 ≤ x ^ 4 by positivity)]

end Continuation.Uniform
end FengWangKac.Boltzmann
