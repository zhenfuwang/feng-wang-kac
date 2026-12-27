import FengWangKac.BoltzmannCutoff
import FengWangKac.BoltzmannMaster
import FengWangKac.BoltzmannSector

/-! # The orthogonal involution interchanging the incoming and dual axes -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}

theorem swap_axes (σ τ : Direction) :
    ∃ R : Orthogonal, R (σ : Velocity) = τ ∧ R (τ : Velocity) = σ := by
  have he := Submodule.reflection_sub ((unit_norm σ).trans (unit_norm τ).symm)
  let K := (Submodule.span ℝ ({(σ : Velocity) - (τ : Velocity)} : Set Velocity))ᗮ
  exact ⟨K.reflection,he,(congrArg K.reflection he.symm).trans
    (Submodule.reflection_reflection K (σ : Velocity))⟩

theorem dot_turn (R : Orthogonal) (h : R (σ : Velocity) = τ) (ζ : Direction) :
    dot τ (turn R ζ) = dot σ ζ := by
  change ⟪(τ : Velocity),R ζ⟫_ℝ = _
  rw [← h,R.inner_map_map]
  rfl

theorem angular_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ τ : Direction) (f : ℝ → ℝ → E) :
    (∫ ζ, f (dot σ ζ) (dot τ ζ) ∂surface) =
      ∫ ζ, f (dot τ ζ) (dot σ ζ) ∂surface := by
  obtain ⟨R,hσ,hτ⟩ := swap_axes σ τ
  rw [← (turn_preserving R).integral_comp' (fun ζ => f (dot τ ζ) (dot σ ζ))]
  simp only [dot_turn R hσ,dot_turn R hτ]

def pairDot (p q : Pair) := ⟪p.1,q.1⟫_ℝ + ⟪p.2,q.2⟫_ℝ

theorem pairDot_comm (p q : Pair) : pairDot p q = pairDot q p := by
  rw [pairDot,pairDot,real_inner_comm p.1,real_inner_comm p.2]

theorem pairDot_eq (p q : Pair) :
    pairDot p q = 2*⟪center p,center q⟫_ℝ + ⟪relative p,relative q⟫_ℝ / 2 := by
  simp only [pairDot,center,relative,real_inner_smul_left,real_inner_smul_right,inner_add_left,
    inner_add_right,inner_sub_left,inner_sub_right]
  ring

theorem outgoing_dot (p q : Pair) (ζ : Direction) :
    pairDot (outgoing p ζ) q = 2*⟪center p,center q⟫_ℝ +
      speed p * speed q / 2 * dot (incoming q) ζ := by
  rw [pairDot_eq,center_outgoing,relative_outgoing,← relative_eq q,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm (incoming q : Velocity) (ζ : Velocity),dot]
  ring

end FengWangKac.Boltzmann
