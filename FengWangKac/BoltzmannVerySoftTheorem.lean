import FengWangKac.BoltzmannAppendixExistence
import FengWangKac.BoltzmannVerySoftRates

/-! # Very soft potentials from the initial density through the particle estimates -/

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

open Appendix

/-- Local conservative existence, uniqueness, the two entropy windows and
the Gaussian exponent refinement for the reference obtained from the datum. -/
theorem very_soft_potentials (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c K s M, u 0 = f ∧ LogSolution b γ u τ c K s (L+1) M ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = f → Interior b γ q τ → EqOn q u (Icc 0 τ)) ∧
      VerySoftRates b γ u τ K s (L+1) := by
  obtain ⟨τ,ht,u,c,K,s,M,hi,hu,hm,he⟩ := local_conservative hf hb hγ hT
  exact ⟨τ,ht,u,c,K,s,M,hi,hu,hm,he,hu.all_rates hγ hb⟩

/-- Uniform regularity and particle estimates on every interval supplied by
a bounded classical solution with an L¹ initial trace. -/
theorem very_soft_classical (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hT : 0 < T)
    (hu : Appendix.Classical b γ u T) (hU : ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ U₀) :
    ∃ c K s M, LogSolution b γ u T c K s (L+1) M ∧
      (∀ t ∈ Icc 0 T, SameMoments (u t) (u 0)) ∧ VerySoftRates b γ u T K s (L+1) := by
  obtain ⟨c,K,s,M,h⟩ := classical_reference hf hb hγ hT hu hU
  exact ⟨c,K,s,M,h,fun _ ht => LongTime.moments h hb.folded hγ ht,h.all_rates hγ hb⟩

end FengWangKac.Boltzmann
