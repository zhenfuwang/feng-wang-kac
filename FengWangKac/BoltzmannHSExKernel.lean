import FengWangKac.BoltzmannHSExCap

/-! # Separating the singular factor from the truncated Gaussian weights -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

theorem speed_far (hγ : VerySoft γ) (hr : 1/2 < r) : r ^ (γ+2) ≤ 2 := by
  have h : γ+2 ≤ 0 := by linarith only [hγ.2]
  have h' : -1 ≤ γ+2 := by linarith only [hγ.1]
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) hr.le h).trans
    ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h').trans_eq ?_)
  norm_num

theorem young_pair (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z^2 ≤ x^2*y) (r : ℝ) :
    z*r ≤ x * (2*y + r^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [sq_nonneg (2*y),sq_nonneg (r^2),mul_nonneg hy (sq_nonneg r)]

/-- Only the singular part of the velocity convolution carries no
exponential weight. Its integral is controlled by the cubic estimate. -/
theorem poly_ceiling (hγ : VerySoft γ) (ha : 0 ≤ a) (hy : 0 ≤ Y) (h : Y ≤ X)
    (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    poly N (a * ceiling r X Y) * r^(γ+2) ≤
      poly N (a * X^2) * (2 * poly N (a * Y^2) + (r^(γ+2))^2) := by
  have hx := show 0 ≤ a * X^2 by positivity
  have hy' := show 0 ≤ a * Y^2 by positivity
  have hX := poly_pos hx N
  have hY := poly_pos hy' N
  unfold ceiling
  split_ifs with hs
  · rw [mul_add,mul_div_assoc']
    exact young_pair hX.le hY.le
      (poly_half hy' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) ha) N) _
  rw [mul_add]
  refine (mul_le_mul (poly_add hx hy' N) (speed_far hγ (not_le.mp hs))
    (Real.rpow_nonneg hr _) (mul_pos hX hY).le).trans ?_
  linarith only [mul_nonneg hX.le (sq_nonneg (r^(γ+2)))]

/-- The truncated Gaussian tested against the density. -/
def weighted (N : ℕ) (a : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  poly N (a * linearEnergy v) * f v

/-- One additional energy factor, paid by decreasing the Gaussian exponent. -/
def charged (N : ℕ) (a : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  linearEnergy v * weighted N a f v

def partner (N : ℕ) (a γ : ℝ) (f : Velocity → ℝ) (v w : Velocity) :=
  2 * weighted N a f w + (speed (v,w) ^ (γ+2))^2 * f w

def cost (N : ℕ) (a γ : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  charged N a f p.1 * partner N a γ f p.1 p.2

theorem weighted_pos (hf : PositiveDensity f) (ha : 0 ≤ a) (N : ℕ) (v : Velocity) :
    0 < weighted N a f v :=
  mul_pos (poly_pos (mul_nonneg ha (linearEnergy_pos v).le) N) (hf.pos _)

theorem charged_pos (hf : PositiveDensity f) (ha : 0 ≤ a) (N : ℕ) (v : Velocity) :
    0 < charged N a f v :=
  mul_pos (linearEnergy_pos _) (weighted_pos hf ha _ _)

theorem cost_nonneg (hf : PositiveDensity f) (ha : 0 ≤ a) (N : ℕ) (γ : ℝ) (p : Pair) :
    0 ≤ cost N a γ f p :=
  mul_nonneg (charged_pos hf ha _ _).le
    (add_nonneg (mul_pos zero_lt_two (weighted_pos hf ha _ _)).le
      (mul_nonneg (sq_nonneg _) (hf.pos _).le))

end FengWangKac.Boltzmann.Continuation.Exponential
