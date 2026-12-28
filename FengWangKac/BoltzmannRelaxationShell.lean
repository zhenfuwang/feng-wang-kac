import FengWangKac.BoltzmannRelaxationLimit
import FengWangKac.BoltzmannMeridian

/-! # Collision invariants on pairs of fixed energy and momentum -/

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

def Invariant (h : Velocity → ℝ) :=
  ∀ v w z y : Velocity, v + w = z + y →
    ‖v‖^2 + ‖w‖^2 = ‖z‖^2 + ‖y‖^2 → h v + h w = h z + h y

theorem shell (hc : center p = center p₀) (he : Boltzmann.energy p = Boltzmann.energy p₀) :
    outgoing p (incoming p₀) = p₀ := by
  have hs : speed p = speed p₀ := by
    have hh : speed p^2 = speed p₀^2 := by
      rw [energy_eq,energy_eq,hc] at he
      linarith only [he]
    exact (sq_eq_sq₀ (speed_nonneg _) (speed_nonneg _)).mp hh
  rw [outgoing,hc,hs,relative_eq,assemble_pair]

theorem log_invariant (hf : ∀ v, 0 < f v) (he : Equilibrium f) : Invariant (logDensity f) := by
  intro v w z y h₁ h₂
  have hc : center (v,w) = center (z,y) := congrArg ((2:ℝ)⁻¹ • ·) h₁
  have hh := he (v,w) (incoming (z,y))
  rw [shell hc h₂] at hh
  change f z*f y = f v*f w at hh
  simpa only [logDensity,Real.log_mul (hf _).ne' (hf _).ne'] using congrArg log hh.symm

theorem Invariant.orthogonal (hh : Invariant h) (hv : ⟪v,w⟫_ℝ = 0) :
    h (v+w) + h 0 = h v + h w :=
  hh _ _ _ _ (add_zero _) (by rw [norm_add_sq_real,hv,norm_zero]; ring)

theorem Invariant.spherical (hh : Invariant h) (v : Velocity) (he : ‖w‖ = ‖z‖) :
    h (v+w) + h (v-w) = h (v+z) + h (v-z) := by
  apply hh
  · abel
  rw [norm_add_sq_real,norm_sub_sq_real,norm_add_sq_real,norm_sub_sq_real,he]
  ring

theorem Invariant.radial (hh : Invariant h) (he : ‖w‖ = ‖z‖) :
    h w + h (-w) = h z + h (-z) := by
  simpa only [zero_add,zero_sub] using hh.spherical 0 he

end Relaxation

end FengWangKac.Boltzmann
