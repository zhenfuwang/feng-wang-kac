import FengWangKac.BoltzmannRelaxationSixth

/-! # Ordering the two energies while keeping both orientations of a collision -/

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

structure Order (p : Pair) (X Y : ℝ) : Prop where
  le : Y ≤ X
  coords : (X = bracket p.1 ∧ Y = bracket p.2) ∨ (X = bracket p.2 ∧ Y = bracket p.1)

theorem Order.lower (h : Order p X₀ Y₀) : 1 ≤ Y₀ := by
  rcases h.coords with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact bracket_ge_one _

theorem Order.small (h : Order p X₀ Y₀) : 0 < Y₀ := zero_lt_one.trans_le h.lower

theorem Order.large (h : Order p X₀ Y₀) : 0 < X₀ := h.small.trans_le h.le

theorem Order.total (h : Order p X₀ Y₀) : Relaxation.total p = X₀^2 + Y₀^2 := by
  rcases h.coords with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact add_comm _ _

theorem Order.difference (h : Order p X₀ Y₀) :
    imbalance p ^ 2 = (X₀^2-Y₀^2)^2 := by
  rw [Relaxation.difference]
  rcases h.coords with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · ring

theorem Order.transverse (h : Order p X₀ Y₀) (σ : Direction) :
    kick p σ ^ 2 ≤ 4 * speed p ^ 2 * Y₀^2 * width p σ := by
  rcases h.coords with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact kick_bound _ _ _ rfl
  · exact kick_bound _ _ _ (offset_inner _ _).symm

theorem Order.speed_le (h : Order p X₀ Y₀) : speed p ≤ 2*X₀ := by
  apply le_of_sq_le_sq _ (mul_nonneg zero_le_two h.large.le)
  linarith only [speed_sq p,total_eq p,h.total,pow_le_pow_left₀ h.small.le h.le 2]

theorem Order.speed_pos (h : Order p X₀ Y₀) (hx : 8*Y₀ ≤ X₀) : 0 < speed p := by
  refine (speed_nonneg p).lt_of_ne fun he => ?_
  have hp := sub_eq_zero.mp (norm_eq_zero.mp (show ‖p.1 - p.2‖ = 0 from he.symm))
  have hh : X₀ = Y₀ := by
    rcases h.coords with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [hp]
  linarith only [h.small,hh,hx]

end Relaxation

end FengWangKac.Boltzmann
