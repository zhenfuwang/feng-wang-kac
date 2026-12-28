import FengWangKac.BoltzmannCoerciveMajorant

/-! # A fast particle paired with a partner in the unit ball -/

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

open Metric

def core (R : ℝ) (f g : Velocity → ℝ) := ∫ v in ball (0:Velocity) R, density f g v

def window (R : ℝ) (f g : Velocity → ℝ) (p : Pair) :=
  (ball (0:Velocity) R)ᶜ.indicator (density f g) p.1 *
  (ball (0:Velocity) 1).indicator (fun _ => (1:ℝ)) p.2

theorem window_int (hi : Integrable (density f g)) (R : ℝ) : Integrable (window R f g) :=
  (hi.indicator measurableSet_ball.compl).mul_prod
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne))

theorem window_mean (hi : Integrable (density f g)) (R : ℝ) :
    (∫ p, window R f g p) = (entropy f g - core R f g) * volume.real (ball (0:Velocity) 1) := by
  refine (integral_prod_mul (μ := volume) (ν := volume)
    ((ball (0:Velocity) R)ᶜ.indicator (density f g))
    ((ball (0:Velocity) 1).indicator (fun _ => (1:ℝ)))).trans ?_
  rw [integral_indicator measurableSet_ball.compl,setIntegral_compl measurableSet_ball hi,
    integral_indicator_const _ measurableSet_ball,smul_eq_mul,mul_one]
  rfl

def tailCoefficient (c C a A : ℝ) :=
  (4*π/3) * coefficient c C a A * volume.real (ball (0:Velocity) 1)

theorem tailCoefficient_pos (hf : TwoGaussians f c C a A) :
    0 < tailCoefficient c C a A := by
  have hp : 0 < volume.real (ball (0:Velocity) 1) := ENNReal.toReal_pos
    (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_pos (mul_pos (by positivity) (coefficient_pos hf)) hp

end HardRelaxation

end FengWangKac.Boltzmann
