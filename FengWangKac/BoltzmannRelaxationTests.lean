import FengWangKac.BoltzmannRelaxationPolynomial

/-! # Equality of collision-invariant integrals after adding the same Gaussian noise -/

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

theorem blur_test (hf : Third f) (ha : 0 < a) (c : ℝ) (z : Velocity) (d : ℝ) :
    (∫ v, polynomial c z d v * blur a f v) =
      ∫ w, ∫ v, polynomial (polynomial c z d w) (z+(2*d) • w) d v
        ∂velocityLaw f ∂thermalLaw ha := by
  letI := velocityLaw_prob hf.density
  have hg := (hf.convolution ha).1
  have hi := hg.test (polynomial_test c z d)
  rw [law_blur hf.density ha] at hi
  rw [← velocityLaw_integral hg.density,law_blur hf.density ha,integral_conv hi]
  exact integral_congr_ae (ae_of_all _ fun w => congrArg
    (fun H : Velocity → ℝ => ∫ v, H v ∂velocityLaw f) (polynomial_shift c z d w))

theorem blur_same (hf : Third f) (hg : Third g) (hs : SameMoments f g) (ha : 0 < a)
    (c : ℝ) (z : Velocity) (d : ℝ) :
    (∫ v, polynomial c z d v * blur a f v) = ∫ v, polynomial c z d v * blur a g v := by
  rw [blur_test hf ha,blur_test hg ha]
  exact integral_congr_ae (ae_of_all _ fun w => same_test hf hg hs _ _ _)

theorem Samples.blur_third (hs : Samples b γ seq g B M) (ha : 0 < a) (n : ℕ) :
    Expected volume (weight 3 (blur a (seq n))) (8 * (moment 3 (thermal a 0) * M)) := by
  obtain ⟨hf,hh⟩ := (hs.finite n).convolution ha
  exact ⟨hf.integrable,hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hs.third n) (moment_nonneg (thermal_density ha 0) _)) (by norm_num))⟩

end Relaxation

end FengWangKac.Boltzmann
