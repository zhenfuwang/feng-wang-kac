import FengWangKac.BoltzmannRelaxationNoise
import FengWangKac.BoltzmannThermalSemigroup

/-! # A uniform L1 error for Gaussian regularization of the samples and the target -/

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

def TranslationBound (f : Velocity → ℝ) (B : ℝ) :=
  ∀ z : Velocity, (∫ v, |f (v-z)-f v|) ≤ ‖z‖ * B

theorem TranslationBound.approximate (ht : TranslationBound f B) (hf : PositiveDensity f)
    (hc : Continuous f) (ha : 0 < a) : velocityL1 (blur a f) f ≤ B * (2*√a) := by
  have hp : 0 ≤ B := by
    obtain ⟨z,hz⟩ := exists_ne (0 : Velocity)
    exact nonneg_of_mul_nonneg_right
      ((integral_nonneg (fun _ => abs_nonneg _)).trans (ht z)) (norm_pos_iff.mpr hz)
  refine average_bound (π₀ := thermalLaw ha)
    (P := fun z v => |f (v-z)-f v|)
    (Continuous.measurable (by unfold Function.uncurry; fun_prop))
    (fun _ _ => abs_nonneg _) (fun z => ?_) ((noise_bound ha).scale hp)
    (fun _ => abs_nonneg _) (noise_error hf ha)
  exact ⟨((hf.integrable.comp_sub_right z).sub' hf.integrable).abs,
    (ht z).trans_eq (mul_comm _ _)⟩

theorem Samples.approximate (hs : Samples b γ seq g B M) (n : ℕ) (ha : 0 < a) :
    velocityL1 (blur a (seq n)) (seq n) ≤ (1+B) * (2*√a) := by
  obtain ⟨_,_,_,_,_,hf⟩ := hs.slice n
  have hc := Appendix.slice_c1 hf
  have ht : TranslationBound (seq n) (1+B) := translation hc (gradient_bound hf (hs.fisher n))
  exact ht.approximate hf.density hc.continuous ha

theorem thermal_translation (hτ : 0 < τ) (w : Velocity) :
    ∃ K, TranslationBound (thermal τ w) K := by
  have hd := thermal_derivatives (half_pos hτ) (half_pos hτ).le (half_pos hτ) le_rfl
    (B' := τ+1) (by linarith)
  rw [add_halves] at hd
  have hc : ContDiff ℝ 1 (thermal τ 0) := hd.smooth.of_le (by norm_num)
  have hi : Integrable (fun v => ‖fderiv ℝ (thermal τ 0) v‖) := by
    refine ((gaussian_integrable_velocity hd.decay).const_mul
      (heatRatio (τ/2) (τ+1-τ/2)*thermalScale (τ+1-τ/2))).mono'
      (hc.continuous_fderiv le_rfl).norm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hd.first v
  refine ⟨∫ v, ‖fderiv ℝ (thermal τ 0) v‖,fun z => ?_⟩
  have he := translation hc ⟨hi,le_rfl⟩ z
  rw [← integral_sub_right_eq_self (f := fun v => |thermal τ 0 (v-z)-thermal τ 0 v|) w] at he
  simpa only [thermal,sub_zero,sub_right_comm _ w z] using he

end Relaxation

end FengWangKac.Boltzmann
