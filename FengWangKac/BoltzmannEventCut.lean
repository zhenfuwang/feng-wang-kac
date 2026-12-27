import FengWangKac.BoltzmannLogAngularFlux

/-! # Angular and energy localization preserving all collision symmetries -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

structure EventCut where
  region : Set Event
  measurable : MeasurableSet region
  reverse : ∀ z, reversal z ∈ region ↔ z ∈ region
  exchange : ∀ z, Boltzmann.exchange z ∈ region ↔ z ∈ region
  mirror : ∀ p σ, (p,Boltzmann.mirror (incoming p) σ) ∈ region ↔ (p,σ) ∈ region

namespace EventCut

variable (U : EventCut)

def compl : EventCut where
  region := U.regionᶜ
  measurable := U.measurable.compl
  reverse z := not_congr (U.reverse z)
  exchange z := not_congr (U.exchange z)
  mirror p σ := not_congr (U.mirror p σ)

def keep (W : Rate) : Rate where
  value z := U.region.indicator W z
  measurable := W.measurable.indicator U.measurable
  nonneg z := indicator_nonneg (fun x _ => W.nonneg x) z
  reverse_eq z := by
    by_cases hz : z ∈ U.region
    · rw [indicator_of_mem hz,indicator_of_mem ((U.reverse z).mpr hz),W.reverse_eq]
    rw [indicator_of_notMem hz,indicator_of_notMem (mt (U.reverse z).mp hz)]
  exchange_eq z := by
    by_cases hz : z ∈ U.region
    · rw [indicator_of_mem hz,indicator_of_mem ((U.exchange z).mpr hz),W.exchange_eq]
    rw [indicator_of_notMem hz,indicator_of_notMem (mt (U.exchange z).mp hz)]

theorem inside (W : Rate) {z : Event} (hz : z ∈ U.region) : U.keep W z = W z :=
  indicator_of_mem hz _

theorem outside (W : Rate) {z : Event} (hz : z ∉ U.region) : U.keep W z = 0 :=
  indicator_of_notMem hz _

theorem support {z : Event} (hz : U.keep W z ≠ 0) : z ∈ U.region :=
  Classical.byContradiction fun h => hz (U.outside W h)

theorem le (W : Rate) (z : Event) : U.keep W z ≤ W z := by
  by_cases hz : z ∈ U.region
  · exact (U.inside W hz).le
  rw [U.outside W hz]
  exact W.nonneg _

theorem axial (h : Axial W) : Axial (U.keep W) := by
  intro p σ
  by_cases hz : (p,σ) ∈ U.region
  · rw [U.inside W hz,U.inside W ((U.mirror p σ).mpr hz),h]
  rw [U.outside W hz,U.outside W (mt (U.mirror p σ).mp hz)]

theorem part (h : SoftPart b γ W K) : SoftPart b γ (U.keep W) K :=
  ⟨h.folded,h.lower,h.upper,fun z => (U.le W z).trans (h.dominated z),
    U.axial h.axial,Rate.bounded_of_le h.bounded (U.le W)⟩

theorem partition (W : Rate) : Combination W (U.keep W) (U.compl.keep W) 1 1 := by
  intro z
  by_cases hz : z ∈ U.region
  · rw [U.inside W hz,U.compl.outside W (show z ∉ U.compl.region from fun h => h hz)]
    ring
  rw [U.outside W hz,U.compl.inside W (show z ∈ U.compl.region from hz)]
  ring

end EventCut

end FengWangKac.Boltzmann
