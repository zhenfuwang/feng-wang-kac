import FengWangKac.BoltzmannPacketSelected

/-! # One fixed Schwartz datum for all the very soft kernels -/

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

theorem Assembly.data [IsFiniteMeasure μ] (h : Assembly μ ν B ε C) (hB : 10^14 ≤ B) :
    Data μ := by
  refine ⟨innerMass B ε,splitConstant ε C,innerMass_pos B h.coefficient,
    (splitConstant_pos h.coefficient h.constant).le,?_⟩
  filter_upwards [h.transverse hB] with j hj
  exact ⟨h.first_mass j,h.second_mass j,hj,h.selected hB j⟩

theorem Balanced.data (h : Balanced B f) (hB : 10^14 ≤ B) : Data (velocityLaw f) := by
  obtain ⟨_,_,_,hf,_⟩ := h.bounds
  haveI := velocityLaw_prob hf.density
  obtain ⟨_,_,_,ha⟩ := h.components.assembly (by linarith)
  exact ha.data hB

/-- All properties of the initial density are chosen before the collision law. -/
structure Example (f : Velocity → ℝ) (c C L : ℝ) : Prop where
  slice : LogSlice f c C (1/512) (10^14) L
  momentum : (∫ v, f v • v) = 0
  energy : (∫ v, ‖v‖^2 * f v) = 3
  hessian : ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ L * bracket v^2
  data : Data (velocityLaw f)

theorem example_exists : ∃ f : SchwartzMap Velocity ℝ, ∃ c C L : ℝ, Example f c C L := by
  obtain ⟨f,h⟩ := candidate_exists (by norm_num : (1:ℝ) ≤ 10^14)
  obtain ⟨c,C,L,hs,hh⟩ := h.bounds
  exact ⟨f,c,C,L,hs,h.totals.momentum,h.totals.energy,hh,h.data le_rfl⟩

theorem Example.gradient (h : Example f c C L) (v : Velocity) :
    ‖fderiv ℝ (logDensity f) v‖ ≤ L * bracket v :=
  h.slice.logControl.first v

end Packets

end FengWangKac.Boltzmann
