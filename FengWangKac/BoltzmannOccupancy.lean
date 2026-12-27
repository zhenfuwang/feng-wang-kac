import FengWangKac.BoltzmannBallCount

/-! # Measurability of the maximal mass over all closed balls -/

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

def fits (ρ : ℝ) (I : Finset (Fin n)) : Set (Configuration n) :=
  {V | ∃ v : Velocity, ∀ i ∈ I, speed (v,V i) ≤ ρ}

theorem fits_closed (ρ : ℝ) (I : Finset (Fin n)) : IsClosed (fits ρ I) := by
  rcases I.eq_empty_or_nonempty with hI|⟨i,hi⟩
  · have he : fits ρ I = Set.univ := Set.eq_univ_of_forall fun _ => ⟨0,by simp [hI]⟩
    rw [he]
    exact isClosed_univ
  let D := Metric.closedBall (0:Velocity) ρ
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let E := {z : Configuration n × D | ∀ j ∈ I, speed (z.1 i + z.2.val,z.1 j) ≤ ρ}
  have he : IsClosed E := by
    unfold E
    simp only [setOf_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (continuous_speed.comp (by fun_prop)) continuous_const
  have hh : fits ρ I = Prod.fst '' E := by
    ext V
    constructor
    · rintro ⟨v,hv⟩
      have hm : v - V i ∈ D := by
        unfold D
        rw [Metric.mem_closedBall,dist_zero_right]
        exact hv i hi
      refine ⟨(V,⟨v-V i,hm⟩),?_,rfl⟩
      change ∀ j ∈ I, speed (V i + (v-V i),V j) ≤ ρ
      rw [add_sub_cancel]
      exact hv
    rintro ⟨⟨V,y⟩,hy,rfl⟩
    exact ⟨V i + y.val,hy⟩
  rw [hh]
  exact isClosedMap_fst_of_compactSpace E he

theorem peakCount_measurable (ρ : ℝ) (I : Finset (Fin n)) :
    Measurable (peakCount ρ I) := by
  apply measurable_of_Ioi
  intro r
  let A := {J : Finset (Fin n) | J ⊆ I ∧ r < (J.card : ℝ)}
  have he : (peakCount ρ I ⁻¹' Ioi r) = ⋃ J : A, fits ρ J.val := by
    ext V
    simp only [mem_preimage,mem_Ioi,mem_iUnion]
    constructor
    · intro hv
      obtain ⟨v,he⟩ := peakCount_attained ρ I V
      rw [← he,ballCount_card] at hv
      exact ⟨⟨_,Finset.filter_subset _ _,hv⟩,v,fun _ hj => (Finset.mem_filter.mp hj).2⟩
    rintro ⟨J,v,hv⟩
    refine J.property.2.trans_le (le_trans ?_ (ballCount_le ρ I V v))
    rw [ballCount_card]
    exact Nat.cast_le.mpr (Finset.card_le_card (fun j hj =>
      Finset.mem_filter.mpr ⟨J.property.1 hj,hv j hj⟩))
  rw [he]
  exact MeasurableSet.iUnion fun J => (fits_closed ρ J.val).measurableSet

theorem occupancy_measurable (ρ : ℝ) (I : Finset (Fin n)) : Measurable (occupancy ρ I) :=
  (peakCount_measurable _ _).div_const _

end FengWangKac.Boltzmann
