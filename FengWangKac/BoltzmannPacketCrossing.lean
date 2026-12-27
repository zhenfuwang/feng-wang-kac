import FengWangKac.BoltzmannPacketAperture

/-! # A transverse hit requires large relative speed and non-grazing deflection -/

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

def Near (R s : ℝ) (v : Velocity) := ‖v-axis s‖ ≤ R/500

def Reaches (R : ℝ) (p : Pair) (σ : Direction) :=
  (outgoing p σ).1 ∈ separated (7*R/10) ∨ (outgoing p σ).2 ∈ separated (7*R/10)

theorem near_speed (hv : Near R s v) (hw : Near R t w) :
    |speed (v,w) - (|s-t|)| ≤ R/250 := by
  have he : inputDistance (v,w) (axis s,axis t) ≤ R/250 :=
    (add_le_add hv hw).trans_eq (by ring)
  have hp := (speed_bound _ _).trans he
  have eq : speed (axis s,axis t) = |s-t| := by
    change ‖axis s - axis t‖ = _
    rw [axis_sub,axis_norm]
  rwa [eq] at hp

theorem center_axis (hv : Near R s v) (hw : Near R t w) :
    ‖center (v,w) - axis ((s+t)/2)‖ ≤ R/500 := by
  have he : inputDistance (v,w) (axis s,axis t) ≤ R/250 :=
    (add_le_add hv hw).trans_eq (by ring)
  have h : center (axis s,axis t) = axis ((s+t)/2) := by
    simp only [center,axis]
    module
  rw [← h]
  exact (center_bound _ _).trans (by linarith only [he])

theorem reach_speed (hv : Near R s v) (hw : Near R t w) (hu : Reaches R (v,w) σ) :
    13*R/10 ≤ speed (v,w) := by
  have hb := center_axis hv hw
  have hp := speed_nonneg (v,w)
  have h : ‖(2:ℝ)⁻¹ • (speed (v,w) • (σ:Velocity))‖ = speed (v,w) / 2 := by
    rw [norm_smul,norm_smul,unit_norm,Real.norm_of_nonneg hp,Real.norm_of_nonneg (by norm_num)]
    ring
  have hr : 0 ≤ R := by linarith only [norm_nonneg (v-axis s),show ‖v-axis s‖ ≤ R/500 from hv]
  rcases hu with hu|hu
  · have hh := (hu ((s+t)/2)).trans (close_triangle _ (center (v,w)) _)
    simp only [outgoing,assemble,add_sub_cancel_left,h] at hh
    linarith
  have hh := (hu ((s+t)/2)).trans (close_triangle _ (center (v,w)) _)
  simp only [outgoing,assemble,sub_right_comm,sub_self,zero_sub,norm_neg,h] at hh
  linarith

theorem reach_shift (hv : Near R s v) (hw : Near R t w) (hu : Reaches R (v,w) σ) :
    3*R/5 ≤ ‖shift (v,w) σ‖ := by
  have hr : 0 ≤ R := by linarith only [norm_nonneg (v-axis s),show ‖v-axis s‖ ≤ R/500 from hv]
  unfold Near at hv hw
  rw [Reaches,outgoing_shift] at hu
  rcases hu with hu|hu
  · have hh := (hu s).trans (close_triangle _ v _)
    simp only [add_sub_cancel_left] at hh
    linarith
  have hh := (hu t).trans (close_triangle _ w _)
  simp only [sub_right_comm,sub_self,zero_sub,norm_neg] at hh
  linarith

theorem reach_strip (hr : 0 < R) (hv : Near R s v) (hw : Near R t w)
    (hs : speed (v,w) ≤ 3*R) (hu : Reaches R (v,w) σ)
    (hσ : 0 ≤ cosine (v,w) σ) : dot (incoming (v,w)) σ ∈ strip := by
  refine ⟨hσ,?_⟩
  have hx := pow_le_pow_left₀ (by positivity) (reach_shift hv hw hu) 2
  rw [shift_square] at hx
  have he := pow_le_pow_left₀ (speed_nonneg _) hs 2
  by_contra! hh
  linarith only [hx,he,sq_pos_of_pos hr,
    mul_le_mul_of_nonneg_left hh.le (sq_nonneg (speed (v,w)))]

end Packets

end FengWangKac.Boltzmann
