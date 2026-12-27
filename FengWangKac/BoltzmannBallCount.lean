import FengWangKac.BoltzmannMaskSum

/-! # Counting particles in a velocity ball and taking the supremum over centers -/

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

open Finset

def ballCount (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) (v : Velocity) :=
  ∑ i ∈ I, closePair ρ (v,V i)

def peakCount (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) :=
  ⨆ v : Velocity, ballCount ρ I V v

def occupancy (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) :=
  peakCount ρ I V / (n:ℝ)

theorem ballCount_card (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) (v : Velocity) :
    ballCount ρ I V v = ((I.filter fun i => speed (v,V i) ≤ ρ).card : ℝ) := by
  simp only [ballCount,closePair,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem ballCount_bounds (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) (v : Velocity) :
    ballCount ρ I V v ∈ Set.Icc 0 (n:ℝ) := by
  rw [ballCount_card]
  refine ⟨by positivity,?_⟩
  exact_mod_cast (card_le_univ (I.filter fun i => speed (v,V i) ≤ ρ)).trans_eq
    (Fintype.card_fin n)

theorem peakCount_bdd (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) :
    BddAbove (Set.range (ballCount ρ I V)) :=
  ⟨n,forall_mem_range.mpr fun v => (ballCount_bounds ρ I V v).2⟩

theorem ballCount_le (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) (v : Velocity) :
    ballCount ρ I V v ≤ peakCount ρ I V := le_ciSup (peakCount_bdd _ _ _) v

theorem peakCount_bounds (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) :
    peakCount ρ I V ∈ Set.Icc 0 (n:ℝ) :=
  ⟨(ballCount_bounds ρ I V 0).1.trans (ballCount_le _ _ _ _),
    ciSup_le fun v => (ballCount_bounds ρ I V v).2⟩

theorem peakCount_attained (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) :
    ∃ v, ballCount ρ I V v = peakCount ρ I V := by
  have hs : (Set.range (ballCount ρ I V)).Finite := by
    refine (Set.finite_range (fun J : Finset (Fin n) => (J.card : ℝ))).subset ?_
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(ballCount_card ρ I V v).symm⟩
  exact (Set.range_nonempty _).csSup_mem hs

theorem occupancy_bounds (hn : 0 < n) (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) :
    occupancy ρ I V ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (peakCount_bounds ρ I V).1 (Nat.cast_nonneg _),
    (div_le_one (by positivity : 0 < (n:ℝ))).mpr (peakCount_bounds ρ I V).2⟩

theorem count_occupancy (hn : 0 < n) (ρ : ℝ) (I : Finset (Fin n)) (V : Configuration n) :
    (n:ℝ) * occupancy ρ I V = peakCount ρ I V :=
  mul_div_cancel₀ _ (by positivity)

end FengWangKac.Boltzmann
