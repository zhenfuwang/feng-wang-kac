import FengWangKac.BoltzmannRelaxationConvolution

/-! # Integrating all collision invariants under matching mass, momentum and energy -/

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

theorem polynomial_test (c : ℝ) (z : Velocity) (d : ℝ) :
    QuadraticTest (polynomial c z d) (‖c‖+‖z‖+‖d‖) := by
  refine ⟨by unfold polynomial; fun_prop,by positivity,fun v => ?_⟩
  have hi := (momentum_test z).bound v
  have he := energy_test.bound v
  rw [one_mul] at he
  have hc := le_mul_of_one_le_right (norm_nonneg c) (linearEnergy_one v)
  rw [polynomial,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hc hi))
    ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left he (norm_nonneg d))))

theorem polynomial_shift (c : ℝ) (z : Velocity) (d : ℝ) (w : Velocity) :
    (fun v => polynomial c z d (w+v)) =
      polynomial (polynomial c z d w) (z+(2*d) • w) d := by
  funext v
  simp only [polynomial,inner_add_left,inner_add_right,real_inner_smul_right,norm_add_sq_real]
  rw [real_inner_comm w v]
  ring

theorem polynomial_mean (hf : Third f) (c : ℝ) (z : Velocity) (d : ℝ) :
    (∫ v, polynomial c z d v ∂velocityLaw f) = c + (∫ v, ⟪v,z⟫_ℝ * f v) +
      d * ∫ v, ‖v‖^2 * f v := by
  letI := velocityLaw_prob hf.density
  have hi := hf.test (momentum_test z)
  have he := hf.test energy_test
  have hj : Integrable (fun v => c + ⟪v,z⟫_ℝ) (velocityLaw f) :=
    (integrable_const _).add hi
  unfold polynomial
  rw [integral_add hj (he.const_mul _),integral_add (integrable_const _) hi,integral_const,
    measureReal_univ_eq_one,one_smul,integral_const_mul,velocityLaw_integral hf.density,
    velocityLaw_integral hf.density]

theorem same_test (hf : Third f) (hg : Third g) (hs : SameMoments f g)
    (c : ℝ) (z : Velocity) (d : ℝ) :
    (∫ v, polynomial c z d v ∂velocityLaw f) = ∫ v, polynomial c z d v ∂velocityLaw g := by
  rw [polynomial_mean hf,polynomial_mean hg,hs.momentum,hs.energy]

end Relaxation

end FengWangKac.Boltzmann
