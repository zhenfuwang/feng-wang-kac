import FengWangKac.BoltzmannPacketLine

/-! # The outgoing collision spheres and their transverse patches -/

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

def face (R s : ℝ) (σ : Direction) : Velocity :=
  axis ((s-R)/2) + ((s+R)/2) • (σ:Velocity)

theorem face_momentum (R s : ℝ) (σ : Direction) :
    face R s σ + face R s (-σ) = axis (s-R) := by
  have he : ((-σ : Direction) : Velocity) = -(σ:Velocity) := rfl
  rw [face,face,he]
  unfold axis
  module

theorem axis_speed (hs : s ∈ segment R) (hr : 0 ≤ R) :
    speed (axis s,axis (-R)) = s+R := by
  change ‖axis s - axis (-R)‖ = _
  rw [axis_sub,axis_norm,sub_neg_eq_add,abs_of_nonneg (by linarith only [hs.1,hr])]

theorem axis_outgoing (hs : s ∈ segment R) (hr : 0 ≤ R) (σ : Direction) :
    outgoing (axis s,axis (-R)) σ = (face R s σ,face R s (-σ)) := by
  have he : ((-σ : Direction) : Velocity) = -(σ:Velocity) := rfl
  rw [outgoing,axis_speed hs hr]
  simp only [center,assemble,face,axis,he]
  ext1 <;> module

theorem face_orthogonal (R s : ℝ) (σ : Direction) :
    ‖face R s σ‖^2 + R * coord (face R s σ) = s * (R + coord (face R s σ)) := by
  have hp := axis_distance (face R s σ) ((s-R)/2)
  rw [show face R s σ - axis ((s-R)/2) = ((s+R)/2) • (σ:Velocity) from
    add_sub_cancel_left _ _,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,sq_abs] at hp
  linarith only [hp]

theorem face_bounds (hs : s ∈ segment R) (hr : 0 ≤ R)
    (hσ : |dot pole σ| ≤ 1/2) :
    ‖face R s σ‖ ≤ R ∧ |coord (face R s σ)| ≤ 11*R/20 ∧ face R s σ ∈ separated (4*R/5) := by
  have hl : 0 ≤ (s+R)/2 := by linarith only [hs.1,hr]
  have hu : (s-R)/2 ≤ 0 := by linarith only [hs.2]
  unfold face
  refine ⟨(norm_add_le _ _).trans ?_,?_,?_⟩
  · rw [axis_norm,abs_of_nonpos hu,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl,unit_norm]
    linarith
  · rw [coord_add,axis_coord,coord_smul]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul,abs_of_nonneg hl,abs_of_nonpos hu]
    have hd : |coord (σ:Velocity)| ≤ 1/2 := hσ
    linarith only [mul_le_mul_of_nonneg_left hd hl,hs.1,hr]
  intro t
  have h := line_far σ hσ ((s-R)/2) ((s+R)/2) t
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 39*R/40)
    (show 39*R/40 ≤ (s+R)/2 by linarith only [hs.1]) 2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [h,hq,sq_nonneg R]

theorem neg_band (hσ : |dot pole σ| ≤ 1/2) : |dot pole (-σ)| ≤ 1/2 := by
  change |⟪(pole:Velocity),-(σ:Velocity)⟫_ℝ| ≤ _
  rw [inner_neg_right,abs_neg]
  exact hσ

end Packets

end FengWangKac.Boltzmann
