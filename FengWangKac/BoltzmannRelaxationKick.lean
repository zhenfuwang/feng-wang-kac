import FengWangKac.BoltzmannRelaxationOffset

/-! # Cancellation of the first variation of the energy imbalance -/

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

theorem kick_eq (p : Pair) (σ : Direction) :
    kick p σ = speed p * ⟪p.1+p.2,offset p σ⟫_ℝ := by
  rw [kick,inner_add_left,offset_inner]
  ring

theorem forward (p : Pair) (σ : Direction) :
    imbalance (outgoing p σ) = cosine p σ * imbalance p + kick p σ := by
  rw [imbalance_inner,imbalance_inner,momentum,relative_outgoing,← relative_eq,
    real_inner_smul_right,real_inner_smul_right,kick_eq,offset,inner_sub_right,
    real_inner_smul_right]
  ring

theorem backward (p : Pair) (σ : Direction) :
    imbalance (outgoing p (mirror (incoming p) σ)) =
      cosine p σ * imbalance p - kick p σ := by
  rw [imbalance_inner,imbalance_inner,momentum,relative_outgoing,← relative_eq,
    real_inner_smul_right,real_inner_smul_right,kick_eq,offset,mirror_vec,inner_sub_right,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  change speed p * (2 * cosine p σ * _ - _) = _
  ring

theorem reflected_square (p : Pair) (σ : Direction) :
    imbalance (outgoing p σ)^2 - imbalance p^2 +
    (imbalance (outgoing p (mirror (incoming p) σ))^2 - imbalance p^2) =
      2 * (kick p σ ^ 2 - imbalance p ^ 2 * width p σ) := by
  rw [forward,backward,width]
  ring

end Relaxation

end FengWangKac.Boltzmann
