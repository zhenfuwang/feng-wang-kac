import FengWangKac.BoltzmannCoerciveReduction
import FengWangKac.BoltzmannWeightedAngular

/-! # All polynomial weights are integrable against the Gaussian envelopes -/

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

theorem gaussian_power (n : ℕ) (ha : 0 < a) :
    Integrable (fun v : Velocity => exp (-a*‖v‖^2) * linearEnergy v ^ n) := by
  induction n generalizing a with
  | zero => simpa using gaussian_integrable_velocity ha
  | succ n ih =>
    refine ((ih (half_pos ha)).const_mul (1+2/a)).mono'
      (by unfold linearEnergy; fun_prop) (ae_of_all _ fun v => ?_)
    have he : exp (-a*‖v‖^2) * linearEnergy v ≤
        (1+2/a) * exp (-(a/2)*‖v‖^2) := by
      simpa [pairBell,pairSize,energy,linearEnergy] using pairBell_size ha (v,0)
    have hn := linearEnergy_pos v
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ exp (-a*‖v‖^2) * linearEnergy v ^ (n+1)),
      pow_succ' (linearEnergy v) n,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (pow_pos hn _).le

theorem gaussian_pair_power (n : ℕ) (ha : 0 < a) :
    Integrable (fun p => pairBell a p * pairSize p ^ n) := by
  induction n generalizing a with
  | zero => simpa using pairBell_integrable ha
  | succ n ih =>
    refine ((ih (half_pos ha)).const_mul (1+2/a)).mono'
      (by unfold pairBell pairSize energy; fun_prop) (ae_of_all _ fun p => ?_)
    have hn := pairSize_pos p
    have hp : 0 < pairBell a p := exp_pos _
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ pairBell a p * pairSize p ^ (n+1)),
      pow_succ',← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pairBell_size ha p) (pow_pos hn _).le

end HardRelaxation

end FengWangKac.Boltzmann
