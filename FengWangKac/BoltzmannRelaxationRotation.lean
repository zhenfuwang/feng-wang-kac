import FengWangKac.BoltzmannRelaxationVanishing

/-! # Volume preserving rotations of relative velocity at fixed center -/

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
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

def turnPair (U : Orthogonal) (p : Pair) := assemble (center p) (U (relative p))

theorem turn_preserves (U : Orthogonal) : MeasurePreserving (turnPair U) volume volume :=
  assemble_preserving.comp (((MeasurePreserving.id (volume : Measure Velocity)).prod
    U.measurePreserving).comp coordinates_preserving)

theorem turn_continuous (U : Orthogonal) : Continuous (turnPair U) :=
  continuous_assemble.comp (continuous_center.prodMk (U.continuous.comp continuous_relative))

theorem turn_center (U : Orthogonal) (p : Pair) : center (turnPair U p) = center p :=
  center_assemble _ _

theorem turn_speed (U : Orthogonal) (p : Pair) : speed (turnPair U p) = speed p := by
  rw [turnPair,speed,relative_assemble,U.norm_map,speed]

theorem turn_outgoing (U : Orthogonal) (p : Pair) (σ : Direction) :
    outgoing (turnPair U p) σ = outgoing p σ := by
  rw [outgoing,turn_center,turn_speed,outgoing]

theorem turn_energy (U : Orthogonal) (p : Pair) : Boltzmann.energy (turnPair U p) =
    Boltzmann.energy p := by
  rw [energy_eq,energy_eq,turn_center,turn_speed]

theorem turn_sub (U : Orthogonal) (p q : Pair) :
    turnPair U (p - q) = turnPair U p - turnPair U q := by
  have hc : center (p - q) = center p - center q := by
    simp only [center,Prod.fst_sub,Prod.snd_sub]
    module
  have hr : relative (p-q) = relative p - relative q := by
    simp only [relative,Prod.fst_sub,Prod.snd_sub]
    abel
  rw [turnPair,hc,hr,map_sub,turnPair,turnPair]
  apply Prod.ext <;> simp only [assemble,Prod.fst_sub,Prod.snd_sub] <;> module

theorem choose_turn (p : Pair) (σ : Direction) : ∃ U : Orthogonal, turnPair U p = outgoing p σ := by
  obtain ⟨U,hU⟩ := move_axis (incoming p) σ
  exact ⟨U,by rw [turnPair,← relative_eq p,map_smul,hU,outgoing]⟩

end Relaxation

end FengWangKac.Boltzmann
