import FengWangKac.BoltzmannRelaxationInvariance
import FengWangKac.BoltzmannGaussianMixture
import FengWangKac.BoltzmannInverseTest
import FengWangKac.BoltzmannGridCompact

/-! # Gaussian regularization of one-particle and two-particle densities -/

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

def blur (a : ℝ) (f : Velocity → ℝ) := smear a (velocityLaw f)

theorem blur_integral (hf : PositiveDensity f) (a : ℝ) (v : Velocity) :
    blur a f v = ∫ w, thermal a w v * f w :=
  velocityLaw_integral hf _

theorem blur_integrable (hf : PositiveDensity f) (ha : 0 < a) (v : Velocity) :
    Integrable (fun w => thermal a w v * f w) := by
  letI := velocityLaw_prob hf
  exact (velocityLaw_integrable hf).mp (thermal_input_integrable ha v)

theorem blur_density (hf : PositiveDensity f) (ha : 0 < a) : PositiveDensity (blur a f) := by
  letI := velocityLaw_prob hf
  exact smear_density ha _

theorem blur_continuous (hf : PositiveDensity f) (ha : 0 < a) : Continuous (blur a f) := by
  letI := velocityLaw_prob hf
  exact smear_continuous ha

theorem blur_bound (hf : PositiveDensity f) (ha : 0 < a) (v : Velocity) :
    |blur a f v| ≤ thermalScale a := by
  letI := velocityLaw_prob hf
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun w => thermal_bound ha w v) |>.trans_eq
    (by rw [measureReal_univ_eq_one,mul_one])

def bellPair (a : ℝ) (p : Pair) :=
  (thermalScale a)^2 * exp (-(1/(2*a)) * Boltzmann.energy p)

theorem bell_pair (p q : Pair) (a : ℝ) :
    bellPair a (p-q) = thermal a q.1 p.1 * thermal a q.2 p.2 := by
  simp only [bellPair,Boltzmann.energy,Prod.fst_sub,Prod.snd_sub,thermal,bell,mul_add,exp_add]
  ring

theorem bell_pair_bound (ha : 0 < a) (p : Pair) : ‖bellPair a p‖ ≤ (thermalScale a)^2 := by
  rw [← sub_zero p,bell_pair,norm_mul,sq]
  exact mul_le_mul (thermal_bound ha _ _) (thermal_bound ha _ _) (norm_nonneg _) (thermalScale_pos ha).le

end Relaxation

end FengWangKac.Boltzmann
