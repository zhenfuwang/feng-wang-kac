import FengWangKac.BoltzmannPowerWeightQuartet

/-! # Integrable mismatch cost at every polynomial order -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
open Weighted
variable {X₀ Y₀ : ℝ}

theorem allowance_meas : Measurable (allowance j₀) := by
  have := continuous_energy.measurable
  unfold allowance pairSize
  fun_prop

theorem penalty_meas : Measurable (penalty j₀) :=
  (allowance_meas j₀).div continuous_speed.measurable

theorem penalty_outgoing (p : Pair) (σ : Direction) :
    penalty j₀ (outgoing p σ) = penalty j₀ p := by
  simp [penalty,allowance]

theorem penalty_swap (p : Pair) : penalty j₀ p.swap = penalty j₀ p := by
  simp [penalty,allowance]

theorem penalty_speed (p : Pair) :
    penalty j₀ p * speed p^2 = allowance j₀ p * speed p := by
  unfold penalty
  by_cases h : speed p = 0
  · simp [h]
  field_simp

theorem penalty_growth (p : Pair) :
    penalty j₀ p * speed p^2 ≤ (2*degree j₀) * pairSize p^(j₀+2) := by
  have hs : speed p ≤ 2*pairSize p := by
    rw [pairSize]
    linarith [speed_sq p,sq_nonneg (speed p - 1),energy_nonneg p]
  rw [penalty_speed]
  refine (mul_le_mul_of_nonneg_left hs (allowance_pos j₀ p).le).trans_eq ?_
  unfold allowance
  ring

theorem cost_int (hf : Datum f C a L) (hγ : VerySoft γ) :
    Integrable (Weighted.weightedCost f (penalty j₀) γ) :=
  weightedCost_integrable hf hγ (penalty_nonneg j₀) (penalty_meas j₀)
    (mul_nonneg zero_le_two (degree_pos j₀).le) (penalty_growth j₀)

theorem mismatch_bound (hf : Datum f C a L) (hγ : VerySoft γ) (b : Angular) :
    Integrable (mismatchCost f (penalty j₀)) (full b γ).law ∧
      (∫ x, mismatchCost f (penalty j₀) x ∂(full b γ).law) ≤
        b.betaTwo/4 * ∫ p, Weighted.weightedCost f (penalty j₀) γ p :=
  weighted_mismatch hf (penalty_nonneg j₀) (penalty_meas j₀)
    (penalty_outgoing j₀) (cost_int j₀ hf hγ) b

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
