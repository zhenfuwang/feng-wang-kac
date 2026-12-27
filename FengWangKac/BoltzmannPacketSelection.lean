import FengWangKac.BoltzmannPacketCrossing

/-! # Selecting opposite packets by their axial centers -/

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

def locations (R : ℝ) := {s : ℝ | s = 0 ∨ s = -R ∨ s ∈ segment R}

theorem locations_le (hr : 0 ≤ R) (hs : s ∈ locations R) : s ∈ Icc (-R) R := by
  rcases hs with rfl|rfl|hs
  · exact ⟨neg_nonpos.mpr hr,hr⟩
  · exact ⟨le_rfl,by linarith⟩
  exact ⟨by linarith only [hs.1,hr],hs.2⟩

theorem locations_far (hr : 0 < R) (hs : s ∈ locations R) (ht : t ∈ locations R)
    (hh : R < |s-t|) :
    s ∈ segment R ∧ t = -R ∨ s = -R ∧ t ∈ segment R := by
  have h₁ := locations_le hr.le hs
  have h₂ := locations_le hr.le ht
  rcases lt_abs.mp hh with h|h
  · left
    constructor
    · rcases hs with rfl|rfl|hs
      · linarith only [h,h₂.1]
      · linarith only [h,h₂.1,hr]
      exact hs
    rcases ht with rfl|rfl|ht
    · linarith only [h,h₁.2]
    · rfl
    linarith only [h,h₁.2,hr,ht.1]
  right
  constructor
  · rcases hs with rfl|rfl|hs
    · linarith only [h,h₂.2]
    · rfl
    linarith only [h,h₂.2,hr,hs.1]
  rcases ht with rfl|rfl|ht
  · linarith only [h,h₁.1]
  · linarith only [h,h₁.1,hr]
  exact ht

theorem reach_select (hr : 0 < R) (hs : s ∈ locations R) (ht : t ∈ locations R)
    (hv : Near R s v) (hw : Near R t w) (hu : Reaches R (v,w) σ) :
    speed (v,w) ∈ Icc R (3*R) ∧
      (s ∈ segment R ∧ t = -R ∨ s = -R ∧ t ∈ segment R) := by
  have h₁ := locations_le hr.le hs
  have h₂ := locations_le hr.le ht
  have hx := reach_speed hv hw hu
  have hd := abs_le.mp (near_speed hv hw)
  have ha : |s-t| ≤ 2*R := abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
  exact ⟨⟨by linarith,by linarith⟩,locations_far hr hs ht (by linarith)⟩

theorem near_low (hr : 0 < R) (hv : Near R s v) : v ∉ separated (7*R/10) :=
  fun h => by linarith only [h s,show ‖v-axis s‖ ≤ R/500 from hv,hr]

theorem ball_high (hz : z ∈ zone R) (ha : A/R ≤ R/20) :
    Metric.closedBall z (A/R) ⊆ separated (7*R/10) := by
  intro v hv
  rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] at hv
  exact separated_close hz.2.2 hv (by linarith)

end Packets

end FengWangKac.Boltzmann
