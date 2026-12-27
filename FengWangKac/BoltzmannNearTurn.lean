import FengWangKac.BoltzmannAxisGap
import FengWangKac.BoltzmannSwapAxes

/-! # An orthogonal transport close to the identity between two axes -/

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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

theorem bisector_sends (e d : Direction) (hp : speed (e,-(d : Velocity)) ≠ 0) :
    axial (incoming (e,-(d : Velocity))) e = d := by
  have hv := Submodule.reflection_sub (v := (e : Velocity)) (w := -(d : Velocity))
    (by simp)
  rw [Submodule.reflection_orthogonal_apply,neg_inj] at hv
  have he : Submodule.span ℝ {(incoming (e,-(d : Velocity)) : Velocity)} =
      Submodule.span ℝ {(e : Velocity) - -(d : Velocity)} := by
    rw [incoming_eq hp,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
      (inv_ne_zero hp))]
    rfl
  simp only [axial,he]
  exact hv

theorem axial_self (e : Direction) : axial e e = e := by
  apply Submodule.reflection_mem_subspace_eq_self
  exact Submodule.subset_span (Set.mem_singleton _)

theorem near_turn (e d : Direction) :
    ∃ R : Orthogonal, R e = d ∧
      ∀ σ : Direction, ‖R σ - (σ : Velocity)‖ ≤ 4*‖(e : Velocity)-d‖ := by
  by_cases hp : speed (e,-(d : Velocity)) = 0
  · obtain ⟨R,hR,_⟩ := swap_axes e d
    refine ⟨R,hR,fun σ => ?_⟩
    have hz : (e : Velocity) = -d := sub_eq_zero.mp (norm_eq_zero.mp hp)
    rw [hz,show -(d : Velocity)-d = (-2:ℝ) • (d : Velocity) by module]
    refine (norm_sub_le _ _).trans ?_
    norm_num [norm_smul]
  let u := incoming (e,-(d : Velocity))
  refine ⟨(axial e).trans (axial u),?_,?_⟩
  · rw [LinearIsometryEquiv.trans_apply,axial_self]
    exact bisector_sends e d hp
  intro σ
  have hu := axial_gap e u (mirror e σ)
  have hh : axial e (mirror e σ) = (σ : Velocity) :=
    Submodule.reflection_reflection _ _
  rw [hh,norm_sub_rev] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (bisector_gap e d) (by norm_num))

theorem near_turn_pair (p p' : Pair) :
    ∃ R : Orthogonal, R (incoming p) = incoming p' ∧ ∀ σ : Direction,
      ‖speed p' • (turn R σ : Velocity) - speed p • (σ : Velocity)‖ ≤
        9 * ‖relative p' - relative p‖ := by
  obtain ⟨R,he,hh⟩ := near_turn (incoming p) (incoming p')
  refine ⟨R,he,fun σ => ?_⟩
  have hu := (mul_le_mul_of_nonneg_left (hh σ) (speed_nonneg p)).trans
    (le_trans (le_of_eq (mul_left_comm _ _ _))
      (mul_le_mul_of_nonneg_left (incoming_gap p p') (by norm_num)))
  rw [norm_sub_rev (relative p)] at hu
  have hs : |speed p' - speed p| ≤ ‖relative p' - relative p‖ :=
    abs_norm_sub_norm_le _ _
  change ‖speed p' • R σ - speed p • (σ : Velocity)‖ ≤ _
  rw [show speed p' • R σ - speed p • (σ : Velocity) =
    (speed p' - speed p) • R σ + speed p • (R σ - (σ : Velocity)) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,R.norm_map,unit_norm,mul_one,Real.norm_eq_abs,
    Real.norm_of_nonneg (speed_nonneg _)]
  linarith only [hs,hu]

end FengWangKac.Boltzmann
