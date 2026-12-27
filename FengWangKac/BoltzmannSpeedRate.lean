import FengWangKac.BoltzmannModeratelySoft
import FengWangKac.BoltzmannEntropyLinear
import FengWangKac.BoltzmannEnergyRate

/-! # Reversible splitting at a fixed relative speed -/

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

namespace Rate

def speedSlice (W : Rate) {U : Set ℝ} (h : MeasurableSet U) : Rate where
  value z := U.indicator (fun _ => W z) (speed (before z))
  measurable := by
    have hs : MeasurableSet {z : Event | speed (before z) ∈ U} :=
      (continuous_speed.measurable.comp measurable_fst) h
    exact W.measurable.indicator hs
  nonneg z := by
    by_cases hz : speed (before z) ∈ U
    · rw [indicator_of_mem hz]
      exact W.nonneg z
    rw [indicator_of_notMem hz]
  reverse_eq z := by
    rw [before_reverse,W.reverse_eq,after,speed_outgoing]
    rfl
  exchange_eq z := by rw [before_exchange,W.exchange_eq,speed_swap]

def near (W : Rate) (ρ : ℝ) := W.speedSlice (measurableSet_Iic (a := ρ))
def far (W : Rate) (ρ : ℝ) := W.speedSlice (measurableSet_Ioi (a := ρ))

theorem near_eq (W : Rate) (ρ : ℝ) (z : Event) :
    W.near ρ z = if speed z.1 ≤ ρ then W z else 0 := by
  by_cases h : speed z.1 ≤ ρ <;> simp [near,speedSlice,before,Set.indicator,h]

theorem far_eq (W : Rate) (ρ : ℝ) (z : Event) :
    W.far ρ z = if ρ < speed z.1 then W z else 0 := by
  by_cases h : ρ < speed z.1 <;> simp [far,speedSlice,before,Set.indicator,h]

theorem near_le (W : Rate) (ρ : ℝ) (z : Event) : W.near ρ z ≤ W z := by
  rw [near_eq]
  split
  · exact le_rfl
  exact W.nonneg z

theorem far_le (W : Rate) (ρ : ℝ) (z : Event) : W.far ρ z ≤ W z := by
  rw [far_eq]
  split
  · exact le_rfl
  exact W.nonneg z

theorem speed_partition (W : Rate) (ρ : ℝ) : Combination W (W.near ρ) (W.far ρ) 1 1 := by
  intro z
  rcases le_or_gt (speed z.1) ρ with h|h
  · simp [near_eq,far_eq,h,not_lt.mpr h]
  simp [near_eq,far_eq,h,not_le.mpr h]

end Rate

structure SoftPart (b : Angular) (γ : ℝ) (W : Rate) (K : ℝ) : Prop where
  folded : b.Folded
  lower : -3 ≤ γ
  upper : γ ≤ 0
  dominated : ∀ z, W z ≤ full b γ z
  axial : Axial W
  bounded : W.pair.Bounded K

def BelowSpeed (W : Rate) (ρ : ℝ) : Prop := ∀ z, ρ < speed z.1 → W z = 0
def OnShell (W : Rate) (ρ : ℝ) : Prop :=
  BelowSpeed W ρ ∧ ∀ z, speed z.1 ≤ ρ/2 → W z = 0

theorem near_speed (W : Rate) (ρ : ℝ) : BelowSpeed (W.near ρ) ρ := by
  intro z hz
  rw [Rate.near_eq,if_neg (not_le.mpr hz)]

theorem BelowSpeed.shell (h : BelowSpeed W ρ) : OnShell (W.far (ρ/2)) ρ := by
  constructor
  · intro z hz
    simp [Rate.far_eq,h z hz]
  intro z hz
  rw [Rate.far_eq,if_neg (not_lt.mpr hz)]

namespace SoftPart

theorem near (h : SoftPart b γ W K) (ρ : ℝ) : SoftPart b γ (W.near ρ) K := by
  refine ⟨h.folded,h.lower,h.upper,fun z => (W.near_le ρ z).trans (h.dominated z),?_,
    Rate.bounded_of_le h.bounded (W.near_le _)⟩
  intro p σ
  rw [Rate.near_eq,Rate.near_eq,h.axial]

theorem far (h : SoftPart b γ W K) (ρ : ℝ) : SoftPart b γ (W.far ρ) K := by
  refine ⟨h.folded,h.lower,h.upper,fun z => (W.far_le ρ z).trans (h.dominated z),?_,
    Rate.bounded_of_le h.bounded (W.far_le _)⟩
  intro p σ
  rw [Rate.far_eq,Rate.far_eq,h.axial]

end SoftPart

end FengWangKac.Boltzmann
