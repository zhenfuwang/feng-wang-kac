import FengWangKac.BoltzmannPacketComparison

/-! # Uniform lower bounds for both incoming regions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

open Metric

theorem ball_first [IsFiniteMeasure μ] (hR : 0 < R) :
    μ (ball 0 R⁻¹) ≤ current μ R (first R) := by
  rw [current,Measure.add_apply]
  refine le_trans (long_lower hR (first_open R).measurableSet ?_) (le_add_right le_rfl)
  intro s hs v hv
  rw [mem_ball,dist_zero_right] at hv
  exact ⟨s,hs,by simpa only [longPoint,add_sub_cancel_left] using hv⟩

theorem ball_second (μ : Measure Velocity) (R : ℝ) :
    μ (ball 0 R⁻¹) ≤ current μ R (second R) := by
  rw [current,Measure.add_apply,shortLaw,Measure.map_apply (short_meas R)
    (second_open R).measurableSet]
  refine le_trans (measure_mono ?_) (le_add_left le_rfl)
  intro v hv
  rw [mem_ball,dist_zero_right] at hv
  change ‖shortPoint R v - axis (-R)‖ < R⁻¹
  simpa only [shortPoint,add_sub_cancel_left] using hv

theorem Assembly.first_mass [IsFiniteMeasure μ] (h : Assembly μ ν B ε C) (j : ℕ) :
    innerMass B ε*packetMass (scale j) ≤ μ.real (first (scale j)) := by
  have hb := zero_le_one.trans h.width
  haveI := offset_finite hb h.coefficient (scale_pos j)
  exact (offset_lower hb h.coefficient (scale_one j)).trans (ENNReal.toReal_mono
    (measure_ne_top _ _) ((ball_first (scale_pos j)).trans (h.ring_le j _)))

theorem Assembly.second_mass [IsFiniteMeasure μ] (h : Assembly μ ν B ε C) (j : ℕ) :
    innerMass B ε*packetMass (scale j) ≤ μ.real (second (scale j)) := by
  exact (offset_lower (zero_le_one.trans h.width) h.coefficient (scale_one j)).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) ((ball_second _ _).trans (h.ring_le j _)))

end Packets

end FengWangKac.Boltzmann
