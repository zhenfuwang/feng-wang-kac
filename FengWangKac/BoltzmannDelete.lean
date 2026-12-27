import FengWangKac.BoltzmannOccupancy

/-! # The effect of omitting a colliding pair from a ball count -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

theorem ballCount_erase (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n)
    (v : Velocity) (i : Fin n) :
    ballCount ρ (I.erase i) V v ≤ ballCount ρ I V v ∧
      ballCount ρ I V v ≤ ballCount ρ (I.erase i) V v + 1 := by
  by_cases hi : i ∈ I
  · have he : ballCount ρ (I.erase i) V v + closePair ρ (v,V i) = ballCount ρ I V v :=
      Finset.sum_erase_add _ _ hi
    rw [← he]
    exact ⟨le_add_of_nonneg_right (closePair_range _ _).1,
      add_le_add le_rfl (closePair_range _ _).2⟩
  simp [Finset.erase_eq_of_notMem hi]

theorem peakCount_erase (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) (i : Fin n) :
    peakCount ρ (I.erase i) V ≤ peakCount ρ I V ∧
      peakCount ρ I V ≤ peakCount ρ (I.erase i) V + 1 := by
  constructor
  · exact ciSup_le fun v => (ballCount_erase ρ I V v i).1.trans (ballCount_le _ _ _ _)
  exact ciSup_le fun v => (ballCount_erase ρ I V v i).2.trans
    (add_le_add (ballCount_le _ _ _ _) le_rfl)

def omitPair (i j : Fin n) := (Finset.univ.erase i).erase j

def ballMass (ρ : ℝ) (V : Configuration n) := occupancy ρ Finset.univ V

theorem ballMass_measurable (ρ : ℝ) : Measurable (ballMass (n := n) ρ) :=
  occupancy_measurable ρ _

theorem ballMass_bounds (hn : 0 < n) (ρ : ℝ) (V : Configuration n) : ballMass ρ V ∈ Icc 0 1 :=
  occupancy_bounds hn _ _ _

theorem omit_price (ρ : ℝ) (V : Configuration n) (i j : Fin n) :
    occupancy ρ (omitPair i j) V ≤ ballMass ρ V ∧
      ballMass ρ V ≤ occupancy ρ (omitPair i j) V + 2/(n:ℝ) := by
  have h := peakCount_erase ρ Finset.univ V i
  have h' := peakCount_erase ρ (Finset.univ.erase i) V j
  refine ⟨div_le_div_of_nonneg_right (h'.1.trans h.1) (Nat.cast_nonneg _),?_⟩
  unfold ballMass occupancy omitPair
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h.2,h'.2]) (Nat.cast_nonneg _)

theorem omitted_invariant (ρ : ℝ) (i j : Fin n) (V : Configuration n) (σ : Direction) :
    occupancy ρ (omitPair i j) (collide i j V σ) = occupancy ρ (omitPair i j) V := by
  have hh : ballCount ρ (omitPair i j) (collide i j V σ) = ballCount ρ (omitPair i j) V := by
    funext v
    apply Finset.sum_congr rfl
    intro k hk
    have hj := Finset.mem_erase.mp hk
    have hi := Finset.mem_erase.mp hj.2
    rw [collide_unaffected V σ hi.1 hj.1]
  unfold occupancy peakCount
  simp_rw [hh]

end FengWangKac.Boltzmann
