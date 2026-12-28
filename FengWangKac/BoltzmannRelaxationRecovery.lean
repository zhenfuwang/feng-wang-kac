import FengWangKac.BoltzmannRelaxationApproximation
import FengWangKac.BoltzmannAppendixTilt
import FengWangKac.BoltzmannAppendixTrace

/-! # Removing the Gaussian smoothing along the original sequence of densities -/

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

theorem Samples.compare (hs : Samples b γ seq g B M) (hg : PositiveDensity g)
    (hc : Continuous g) (ht : TranslationBound g K) (ha : 0 < a) (n : ℕ) :
    velocityL1 (seq n) g ≤
      velocityL1 (blur a (seq n)) (blur a g) + (1+B+K) * (2*√a) := by
  have hf := hs.density n
  have hi := (blur_density hf ha).integrable
  have hj := (blur_density hg ha).integrable
  have h₁ := l1_triangle hf.integrable hg.integrable hi
  have h₂ := l1_triangle hg.integrable hi hj
  rw [velocityL1_comm (seq n) (blur a (seq n))] at h₁
  rw [velocityL1_comm g (blur a g)] at h₂
  linarith only [h₁,h₂,hs.approximate n ha,ht.approximate hg hc ha]

theorem Samples.converge (hs : Samples b γ seq (thermal τ w) B M)
    (hb : MildKernel b γ) (hγ : VerySoft γ) (hτ : 0 < τ) :
    Tendsto (fun n => velocityL1 (seq n) (thermal τ w)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := thermal_translation hτ w
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n =>
    hx.trans_le (velocityL1_nonneg _ _),fun ε hε => ?_⟩
  have hs₀ := (((stepSize_limit 1).sqrt.const_mul 2).const_mul (1+B+K))
  rw [Real.sqrt_zero,mul_zero,mul_zero] at hs₀
  obtain ⟨k,hk⟩ := (hs₀.eventually (gt_mem_nhds hε)).exists
  have ha := (stepSize_range zero_lt_one k).1
  have hh := hs.smoothed hb hγ (third_thermal hτ w) (thermal_equilibrium _ _) ha
  have he := hh.add_const ((1+B+K) * (2*√(stepSize 1 k)))
  rw [zero_add] at he
  filter_upwards [he.eventually (gt_mem_nhds hk)] with n hn
  exact (hs.compare (thermal_density hτ w) (continuous_thermal _ _) hK ha n).trans_lt hn

end Relaxation

end FengWangKac.Boltzmann
