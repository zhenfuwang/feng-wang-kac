import FengWangKac.BoltzmannCoerciveSquares
import FengWangKac.BoltzmannLocalMoments

/-! # Normalized logarithms and density differences with matching moments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

def signal (r : ℝ) (f g : Velocity → ℝ) (v : Velocity) := r * logGap f g v

def current (r : ℝ) (f g : Velocity → ℝ) (v : Velocity) := r * (f v - g v)

structure Trial (c C a A : ℝ) (g f : Velocity → ℝ) (r : ℝ) : Prop where
  base : TwoGaussians g c C a A
  bounds : TwoGaussians f c C a A
  base_meas : Measurable g
  meas : Measurable f
  law : PositiveDensity f
  eqm : Equilibrium g
  moments : SameMoments f g
  unit : r^2 * entropy f g = 1

namespace Trial
variable (d : Trial c C a A g f r)
include d

theorem entropy_int : Integrable (density f g) :=
  density_int d.bounds d.base d.meas d.base_meas

theorem prod_int : Integrable (cost f) events := cost_int d.bounds d.law d.meas

theorem signal_meas : Measurable (signal r f g) :=
  measurable_const.mul (d.meas.log.sub d.base_meas.log)

theorem current_meas : Measurable (current r f g) :=
  measurable_const.mul (d.meas.sub d.base_meas)

omit d in
theorem dual (v : Velocity) :
    current r f g v * signal r f g v = r^2 * density f g v := by
  unfold current signal logGap density contrast
  ring

theorem signal_sq (v : Velocity) :
    bell c A v * signal r f g v ^ 2 ≤ r^2 * density f g v := by
  rw [signal,mul_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_min (d.bounds.lower v) (d.base.lower v))
    (sq_nonneg _)).trans (log_square (d.bounds.pos _) (d.base.pos _))

theorem current_sq (v : Velocity) :
    current r f g v ^ 2 ≤ bell C a v * (r^2 * density f g v) := by
  rw [current,mul_pow,mul_left_comm (bell C a v)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (diff_square (d.bounds.pos _) (d.base.pos _)).trans (mul_le_mul_of_nonneg_right
    (max_le (d.bounds.upper v) (d.base.upper v)) (density_nonneg d.bounds d.base v))

end Trial

end HardRelaxation

end FengWangKac.Boltzmann
