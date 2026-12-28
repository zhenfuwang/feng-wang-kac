import FengWangKac.BoltzmannRelaxationBoth

/-! # Absorbing the mixed terms with a coefficient independent of time -/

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

def coefficient (γ B M : ℝ) := 512 * (M + radialCost γ B) + 1

theorem coefficient_pos (hf : PositiveDensity f) (γ : ℝ)
    (hB : Expected volume (fun w => f w^3) B) : 0 < coefficient γ B (moment 2 f) := by
  have hb := (integral_nonneg (fun w => pow_nonneg (hf.pos w).le 3)).trans hB.le
  have hm := moment_nonneg hf 2
  have hi : 0 ≤ ∫ z, localPower γ z := integral_nonneg (localPower_nonneg γ)
  unfold coefficient radialCost
  positivity

theorem cost_mean (hf : LogSlice f c C a A' L) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (he : A = coefficient γ B (moment 2 f)) (R : ℝ) :
    Expected volume (costPair γ A R f) (2*A*R^3 - 2*moment 3 f) := by
  have hp : Integrable (product f f) := hf.density.integrable.mul_prod hf.density.integrable
  have hm : (∫ p, product f f p) = 1 := by
    refine (integral_prod_mul f f).trans ?_
    rw [hf.density.mass,one_mul]
  have hx := mixed_mean hf hγ hB
  obtain ⟨hi,hh⟩ := both_integral hx.integrable
  obtain ⟨hj,hk⟩ := first_moment hf
  rw [cost_decomp]
  have h₀ : Integrable (fun p => 2*A*R^3 * product f f p + 512 * both (mixed γ f) p) :=
    (hp.const_mul (2*A*R^3)).add (hi.const_mul 512)
  refine ⟨h₀.sub (hj.const_mul A),?_⟩
  rw [integral_sub h₀ (hj.const_mul A),integral_add (hp.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,hm,hh,hk,he,coefficient]
  linarith only [hx.le]

end Relaxation

end FengWangKac.Boltzmann
