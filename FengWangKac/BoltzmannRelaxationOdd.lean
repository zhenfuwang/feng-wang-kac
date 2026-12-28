import FengWangKac.BoltzmannRelaxationShell
import Mathlib.Topology.Instances.RealVectorSpace

/-! # The odd part of every continuous collision invariant is linear -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

theorem perpendicular (v w : Velocity) : ∃ z : Velocity, ‖w‖ = ‖z‖ ∧ ⟪v,z⟫_ℝ = 0 := by
  obtain ⟨U,he⟩ := move_axis pole (incoming (v,0))
  have hv : ‖v‖ • U (pole : Velocity) = v := by
    rw [he]
    simpa only [speed,relative,sub_zero] using relative_eq (v,0)
  refine ⟨‖w‖ • U (equator : Velocity),?_,?_⟩
  · rw [norm_smul,U.norm_map,unit_norm,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  conv_lhs => lhs; rw [← hv]
  rw [real_inner_smul_left,real_inner_smul_right,U.inner_map_map]
  change ‖v‖ * (‖w‖ * dot pole equator) = _
  rw [pole_equator,mul_zero,mul_zero]

theorem Invariant.parallelogram (hh : Invariant h) (v w : Velocity) :
    h (v+w) + h (v-w) = 2*h v + h w + h (-w) - 2*h 0 := by
  obtain ⟨z,hz,ho⟩ := perpendicular v w
  have hn : ⟪v,-z⟫_ℝ = 0 := by rw [inner_neg_right,ho,neg_zero]
  rw [hh.spherical v hz,sub_eq_add_neg v z]
  linarith only [hh.orthogonal ho,hh.orthogonal hn,hh.radial hz]

def oddPart (h : Velocity → ℝ) (v : Velocity) := (h v - h (-v))/2

theorem Invariant.add (hh : Invariant h) (v w : Velocity) :
    oddPart h (v+w) = oddPart h v + oddPart h w := by
  have hv := hh.parallelogram v (-w)
  have hw := hh.parallelogram (-w) v
  rw [neg_neg,sub_neg_eq_add] at hv
  rw [add_comm (-w),show -w-v = -(v+w) by abel] at hw
  unfold oddPart
  linarith only [hv,hw]

theorem Invariant.linear (hh : Invariant h) (hc : Continuous h) :
    ∃ z : Velocity, ∀ v, oddPart h v = ⟪v,z⟫_ℝ := by
  let P : Velocity →+ ℝ := ⟨⟨oddPart h,by simp [oddPart]⟩,hh.add⟩
  have hd : Continuous P := by change Continuous (oddPart h); unfold oddPart; fun_prop
  let G := P.toRealLinearMap hd
  refine ⟨(InnerProductSpace.toDual ℝ Velocity).symm G,fun v => ?_⟩
  rw [real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := G) (x := v)).symm

end Relaxation

end FengWangKac.Boltzmann
