import FengWangKac.BoltzmannRelaxationBlur

/-! # Factorization of the pair convolution and covariance under rotations -/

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

def kernel (a : ℝ) (f : Velocity → ℝ) (p q : Pair) :=
  bellPair a (p-q) * product f f q

theorem kernel_eq (a : ℝ) (f : Velocity → ℝ) (p q : Pair) :
    kernel a f p q = (thermal a q.1 p.1 * f q.1) * (thermal a q.2 p.2 * f q.2) := by
  rw [kernel,bell_pair,product]
  ring

theorem kernel_int (hf : PositiveDensity f) (ha : 0 < a) (p : Pair) :
    Integrable (kernel a f p) := by
  refine ((blur_integrable hf ha p.1).mul_prod (blur_integrable hf ha p.2)).congr ?_
  exact ae_of_all _ fun q => (kernel_eq a f p q).symm

theorem blur_product (hf : PositiveDensity f) (a : ℝ) (p : Pair) :
    product (blur a f) (blur a f) p = ∫ q, kernel a f p q := by
  rw [product,blur_integral hf,blur_integral hf]
  simp_rw [kernel_eq]
  exact (integral_prod_mul (fun w => thermal a w p.1 * f w)
    (fun w => thermal a w p.2 * f w)).symm

theorem rotated_kernel (U : Orthogonal) (f : Velocity → ℝ) (a : ℝ) (p q : Pair) :
    kernel a f (turnPair U p) (turnPair U q) =
      bellPair a (p-q) * product f f (turnPair U q) := by
  rw [kernel,← turn_sub,bellPair,turn_energy,bellPair]

theorem kernel_bound (U : Orthogonal) (f : Velocity → ℝ) (ha : 0 < a) (p q : Pair) :
    ‖kernel a f (turnPair U p) (turnPair U q) - kernel a f p q‖ ≤
      (thermalScale a)^2 * rotatedGap U f q := by
  rw [rotated_kernel,kernel,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (bell_pair_bound ha _) (norm_nonneg _)

end Relaxation

end FengWangKac.Boltzmann
