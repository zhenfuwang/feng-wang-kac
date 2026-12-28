import FengWangKac.BoltzmannRelaxationThird

/-! # Third moment control and quadratic tests for Gaussian regularizations -/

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

theorem Third.convolution (hf : Third f) (ha : 0 < a) :
    Third (blur a f) ∧ moment 3 (blur a f) ≤ 8 * (moment 3 (thermal a 0) * moment 3 f) := by
  letI := velocityLaw_prob hf.density
  have hg := third_thermal ha 0
  have hm : Continuous bracket := by unfold bracket; fun_prop
  have hi : Integrable (fun p : Pair => 8 * (bracket p.1^3 * bracket p.2^3))
      ((thermalLaw ha).prod (velocityLaw f)) := (hg.law.mul_prod hf.law).const_mul _
  have hj : Integrable (fun p : Pair => bracket (p.1+p.2)^3)
      ((thermalLaw ha).prod (velocityLaw f)) := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (pow_nonneg (bracket_pos _).le _)]
    exact sum_cube _ _
  have hk : Integrable (fun v => bracket v^3) (velocityLaw (blur a f)) := by
    rw [law_blur hf.density ha,Measure.conv,integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hj
  have hh := blur_density hf.density ha
  refine ⟨⟨hh,(velocityLaw_integrable hh).mp hk⟩,?_⟩
  rw [← law_moment hh,law_blur hf.density ha,Measure.conv,integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono hj hi (fun p => sum_cube p.1 p.2)).trans_eq ?_
  rw [integral_const_mul,integral_prod_mul (fun v => bracket v^3) (fun v => bracket v^3),law_moment hf.density]
  exact congrArg (fun r => 8*(r*moment 3 f)) (law_moment hg.density)

theorem Third.test (hf : Third f) (h : QuadraticTest ψ K) : Integrable ψ (velocityLaw f) := by
  refine (hf.law.const_mul K).mono' h.measurable.aestronglyMeasurable ?_
  filter_upwards with v
  refine (h.bound v).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  change 1+‖v‖^2 ≤ bracket v^3
  rw [← bracket_sq]
  exact pow_le_pow_right₀ (bracket_ge_one v) (by decide)

end Relaxation

end FengWangKac.Boltzmann
