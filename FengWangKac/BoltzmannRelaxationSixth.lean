import FengWangKac.BoltzmannRelaxationKick

/-! # The exact reflected increment of the sixth moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

def sixth (v : Velocity) := bracket v ^ 6

def total (p : Pair) := bracket p.1 ^ 2 + bracket p.2 ^ 2

def gain (p : Pair) (σ : Direction) :=
  total p * (kick p σ ^ 2 - imbalance p ^ 2 * width p σ)

theorem total_eq (p : Pair) : total p = 2 + energy p := by
  rw [total,bracket_sq,bracket_sq,energy]
  ring

theorem total_pos (p : Pair) : 0 < total p := by
  rw [total_eq]
  exact add_pos_of_pos_of_nonneg zero_lt_two (energy_nonneg _)

theorem difference (p : Pair) :
    imbalance p = bracket p.1 ^ 2 - bracket p.2 ^ 2 := by
  rw [bracket_sq,bracket_sq,imbalance]
  ring

theorem cubes (p : Pair) :
    pairSum sixth p = (total p ^ 3 + 3 * total p * imbalance p ^ 2) / 4 := by
  rw [pairSum,difference,total,sixth,sixth]
  ring

theorem change (p : Pair) (σ : Direction) :
    pairSum sixth (outgoing p σ) - pairSum sixth p =
      3/4 * total p * (imbalance (outgoing p σ) ^ 2 - imbalance p ^ 2) := by
  have he : total (outgoing p σ) = total p := by rw [total_eq,total_eq,energy_outgoing]
  rw [cubes,cubes,he]
  ring

theorem sixth_formula (p : Pair) (σ : Direction) :
    mirrorSum (pairSum sixth) p σ = 3/2 * gain p σ := by
  rw [mirrorSum,change,change,← mul_add,reflected_square,gain]
  ring

end Relaxation

end FengWangKac.Boltzmann
