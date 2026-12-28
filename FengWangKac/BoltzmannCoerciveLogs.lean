import FengWangKac.BoltzmannCoerciveScalar
import FengWangKac.BoltzmannProfileEntropy
import FengWangKac.BoltzmannGaussianOperator

/-! # Logarithmic and contrast bounds under a common Gaussian sandwich -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

def logGap (f g : Velocity → ℝ) (v : Velocity) := log (f v) - log (g v)

def density (f g : Velocity → ℝ) (v : Velocity) := contrast (f v) (g v)

theorem one_sided (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (v : Velocity) : logGap f g v ≤ logCost c C A * (1+‖v‖^2) := by
  have hl := log_le_log (mul_pos hg.lower_pos (exp_pos _)) (hg.lower v)
  rw [log_mul hg.lower_pos.ne' (exp_pos _).ne',log_exp] at hl
  have hu := log_le_log (hf.pos v) (hf.upper_const v)
  unfold logGap logCost
  linarith only [hl,hu,le_abs_self (log C - log c),hf.exponent,
    mul_nonneg (abs_nonneg (log C - log c)) (sq_nonneg ‖v‖)]

theorem distance_le (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (v : Velocity) : distance (f v) (g v) ≤ logCost c C A * (1+‖v‖^2) := by
  apply abs_le.mpr
  exact ⟨neg_le.mp (by rw [neg_sub]; exact one_sided hg hf v),one_sided hf hg v⟩

theorem density_nonneg (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (v : Velocity) : 0 ≤ density f g v := contrast_nonneg (hf.pos v) (hg.pos v)

theorem density_le (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (v : Velocity) :
    density f g v ≤ bell C a v * (logCost c C A * (1+‖v‖^2)) :=
  (contrast_linear (hf.pos v) (hg.pos v)).trans (mul_le_mul
    (max_le (hf.upper v) (hg.upper v)) (distance_le hf hg v) (distance_nonneg _ _)
    ((hf.pos v).le.trans (hf.upper v)))

end HardRelaxation

end FengWangKac.Boltzmann
