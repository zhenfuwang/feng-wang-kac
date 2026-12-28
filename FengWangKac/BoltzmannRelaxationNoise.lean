import FengWangKac.BoltzmannRelaxationTranslation
import FengWangKac.BoltzmannThermalMoments

/-! # Representation of Gaussian regularization as small random translations -/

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

theorem noise_bound (ha : 0 < a) :
    Expected (thermalLaw ha) (fun v => ‖v‖) (2*√a) := by
  have he : Expected (thermalLaw ha) (fun v => ‖v‖^2) (3*a) :=
    ⟨(thermal_proxy ha).integrable_energy,(thermal_moments ha).1.le⟩
  have hs := Real.sqrt_pos.mpr ha
  have hi := (he.add (Expected.const _ a)).scale (by positivity : 0 ≤ 1/(2*√a))
  refine (hi.trans ?_).mono (by fun_prop) (fun _ => norm_nonneg _) (fun v => ?_)
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt ha.le]
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖v‖-√a),Real.sq_sqrt ha.le]

theorem blur_translate (hf : PositiveDensity f) (ha : 0 < a) (v : Velocity) :
    Integrable (fun z => f (v-z)) (thermalLaw ha) ∧
      blur a f v = ∫ z, f (v-z) ∂thermalLaw ha := by
  have he : (fun z => f (v-z) * thermal a 0 z) =
      fun z => thermal a (v-z) v * f (v-z) := by
    ext z
    rw [mul_comm]
    simp [thermal]
  constructor
  · apply (velocityLaw_integrable (thermal_density ha 0)).mpr
    rw [he]
    exact (integrable_comp_sub_left _ v).mpr (blur_integrable hf ha v)
  · rw [blur_integral hf,(thermal_density ha 0).integral_law,he]
    exact (integral_sub_left_eq_self (fun w => thermal a w v * f w) volume v).symm

theorem noise_error (hf : PositiveDensity f) (ha : 0 < a) (v : Velocity) :
    |blur a f v-f v| ≤ ∫ z, |f (v-z)-f v| ∂thermalLaw ha := by
  obtain ⟨hi,he⟩ := blur_translate hf ha v
  have hh := norm_integral_le_integral_norm (μ := thermalLaw ha)
    (fun z => f (v-z)-f v)
  rw [integral_sub hi (integrable_const _),← he] at hh
  simpa [Real.norm_eq_abs] using hh

end Relaxation

end FengWangKac.Boltzmann
