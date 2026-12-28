import FengWangKac.BoltzmannCoerciveSignals
import FengWangKac.BoltzmannCoerciveFive

/-! # Controlling the additive collision defect of a normalized logarithm -/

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

namespace Trial
variable (d : Trial c C a A g f r)
include d

theorem violation_eq (e : Event) :
    violation (signal r f g) e =
      r * (log (product f f (before e)) - log (product f f (after e))) := by
  have h : log (product g g (after e)) = log (product g g (before e)) :=
    congrArg log (d.eqm _ _)
  simp only [product,log_mul (d.base.pos _).ne' (d.base.pos _).ne'] at h
  simp only [violation,pairSum,signal,logGap,product,
    log_mul (d.law.pos _).ne' (d.law.pos _).ne']
  linarith only [congrArg (r * ·) h]

theorem violation_square (e : Event) :
    c^2 * pairBell A (before e) * violation (signal r f g) e ^ 2 ≤
      r^2 * LongTime.dissipationDensity f e := by
  have hl := d.bounds.pair_lower (after e)
  rw [show pairBell A (after e) = pairBell A (before e) by
    simp only [pairBell,after,before,energy_outgoing]] at hl
  rw [d.violation_eq,mul_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (le_min (d.bounds.pair_lower (before e)) hl)
    (sq_nonneg _)).trans ?_
  exact (log_square (product_pos d.law _) (product_pos d.law _)).trans_eq (contrast_comm _ _)

theorem violation_cost (e : Event) :
    speed (before e) * (c^2 * pairBell A (before e) * violation (signal r f g) e ^ 2) ≤
      r^2 * cost f e := by
  unfold cost
  rw [mul_left_comm (r^2)]
  exact mul_le_mul_of_nonneg_left (d.violation_square e) (speed_nonneg _)

end Trial

end HardRelaxation

end FengWangKac.Boltzmann
