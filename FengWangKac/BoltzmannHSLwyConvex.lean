import FengWangKac.BoltzmannHSLwxPredictive

/-! # Clipped quadratic energies on the positive half-line -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

variable {B₁ : Configuration k → Velocity → ℝ}
variable {T₁ : Configuration k × Velocity → ℝ}

variable {m : ℕ} {S : Sequence A₁}
variable {B₂ : ℕ → Configuration k → Velocity → ℝ}

variable {B : ∀ n, Conditional A₁ I n}
variable {f₂ : (ℕ → Velocity) → Velocity → ℝ}
variable {Y₁ : (ℕ → Velocity) × Velocity → ℝ}

variable {a₁ a₂ : ℝ}

/-- Linear continuation of the square beyond the clipping level. -/
def clippedSquare (K a : ℝ) := 2 * (min a K * a) - min a K ^ 2

theorem clippedSquare_range (ha : 0 ≤ a₁) (hK : 0 ≤ K) :
    0 ≤ clippedSquare K a₁ ∧ clippedSquare K a₁ ≤ (2*K)*a₁ := by
  unfold clippedSquare
  have h : 0 ≤ min a₁ K := le_min ha hK
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left a₁ K) h]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_right a₁ K) ha,sq_nonneg (min a₁ K)]

theorem clippedSquare_deficit (K a b : ℝ) :
    (min a K - min b K)^2 ≤
      clippedSquare K a - clippedSquare K b - 2 * (min b K * a - min b K * b) := by
  unfold clippedSquare
  rcases le_total a K with ha|ha
  · rw [min_eq_left ha]
    exact le_of_eq (by ring)
  rw [min_eq_right ha]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (min_le_right b K))]

theorem clippedSquare_variation (ha : 0 ≤ a₁) (hb : 0 ≤ a₂) (hK : 0 ≤ K)
    (hδ : 0 < δ) :
    |a₁-a₂| ≤ (a₁ - min a₁ K + (a₂ - min a₂ K)) + (min a₁ δ + min a₂ δ) +
      δ⁻¹ * (min a₁ K - min a₂ K)^2 := by
  have he (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      min a K - min b K ≤ min a δ + δ⁻¹ * (min a K - min b K)^2 := by
    have hp := le_min hb hK
    rcases le_total (min a K - min b K) δ with h|h
    · have hh : min a K - min b K ≤ min a δ :=
        le_min (sub_le_self _ hp |>.trans (min_le_left a K)) h
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    refine le_add_of_nonneg_of_le (le_min ha hδ.le) ?_
    rw [le_inv_mul_iff₀ hδ,pow_two]
    exact mul_le_mul_of_nonneg_right h (hδ.le.trans h)
  have h₁ := he a₁ a₂ ha hb
  have h₂ := he a₂ a₁ hb ha
  rw [sub_sq_comm (min a₂ K)] at h₂
  rw [abs_le]
  constructor
  · linarith only [h₂,le_min ha hδ.le,min_le_left a₁ K]
  linarith only [h₁,le_min hb hδ.le,min_le_left a₂ K]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
