import FengWangKac.BoltzmannRelaxationClassification

/-! # Convolution estimates using a finite third moment -/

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

structure Third (f : Velocity → ℝ) : Prop where
  density : PositiveDensity f
  integrable : Integrable (weight 3 f)

theorem third_slice (hf : LogSlice f c C a A L) : Third f :=
  ⟨hf.density,weight_int hf (by decide)⟩

theorem third_thermal (ha : 0 < a) (w : Velocity) : Third (thermal a w) := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary ha w
  exact ⟨hg.density,moment_int hg.density hg.bounds (by decide)⟩

theorem Samples.finite (h : Samples b γ seq g B M) (n : ℕ) : Third (seq n) := by
  obtain ⟨_,_,_,_,_,hf⟩ := h.slice n
  exact third_slice hf

theorem Third.law (hf : Third f) : Integrable (fun v => bracket v^3) (velocityLaw f) :=
  (velocityLaw_integrable hf.density).mpr hf.integrable

theorem law_moment (hf : PositiveDensity f) : (∫ v, bracket v^3 ∂velocityLaw f) = moment 3 f :=
  velocityLaw_integral hf _

theorem law_blur (hf : PositiveDensity f) (ha : 0 < a) :
    velocityLaw (blur a f) = thermalLaw ha ∗ velocityLaw f := by
  letI := velocityLaw_prob hf
  rw [Measure.conv_comm]
  exact smear_law ha

theorem sum_cube (v w : Velocity) :
    bracket (v+w)^3 ≤ 8 * (bracket v^3 * bracket w^3) := by
  have he := bracket_le_dist_add (v+w) w
  rw [add_sub_cancel_right] at he
  have hv := mul_le_mul_of_nonneg_left (bracket_ge_one w) (bracket_pos v).le
  have hw := mul_le_mul_of_nonneg_right (bracket_ge_one v) (bracket_pos w).le
  have hh : bracket (v+w) ≤ 2 * (bracket v * bracket w) := by
    linarith only [he,hv,hw,norm_le_bracket v]
  exact (pow_le_pow_left₀ (bracket_pos _).le hh 3).trans_eq (by ring)

end Relaxation

end FengWangKac.Boltzmann
