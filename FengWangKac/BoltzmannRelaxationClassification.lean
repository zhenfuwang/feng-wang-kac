import FengWangKac.BoltzmannRelaxationAdditive

/-! # Classification of continuous collision invariants and logarithms of equilibria -/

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

def polynomial (c : ℝ) (z : Velocity) (d : ℝ) (v : Velocity) :=
  c + ⟪v,z⟫_ℝ + d * ‖v‖^2

theorem Invariant.classify (hh : Invariant h) (hc : Continuous h) :
    ∃ c z d, h = polynomial c z d := by
  obtain ⟨z,hz⟩ := hh.linear hc
  have hp : Continuous (profile h) := by unfold profile evenPart; fun_prop
  refine ⟨h 0,z,profile h 1,?_⟩
  funext v
  have he := linear_profile hp (fun _ _ => hh.profile_add) (sq_nonneg ‖v‖)
  rw [hh.profile_eq] at he
  rw [polynomial,← hz]
  unfold evenPart at he
  unfold oddPart
  linarith only [he]

theorem classify (hc : Continuous f) (hf : ∀ v, 0 < f v) (he : Equilibrium f) :
    ∃ c z d, logDensity f = polynomial c z d :=
  (log_invariant hf he).classify (hc.log (fun v => (hf v).ne'))

theorem polynomial_sub (c C : ℝ) (v w : Velocity) (s t : ℝ) :
    polynomial c v s - polynomial C w t = polynomial (c-C) (v-w) (s-t) := by
  funext x
  simp only [polynomial,Pi.sub_apply,inner_sub_right]
  ring

theorem comparison (hc : Continuous f) (hf : ∀ v, 0 < f v) (he : Equilibrium f)
    (hc' : Continuous g) (hg : ∀ v, 0 < g v) (he' : Equilibrium g) :
    ∃ c z d, logDensity f - logDensity g = polynomial c z d := by
  obtain ⟨c,v,s,h⟩ := classify hc hf he
  obtain ⟨C,w,t,h'⟩ := classify hc' hg he'
  rw [h,h']
  exact ⟨_,_,_,polynomial_sub c C v w s t⟩

end Relaxation

end FengWangKac.Boltzmann
