import FengWangKac.BoltzmannFisherParts
import FengWangKac.BoltzmannAppendixTilt
import FengWangKac.BoltzmannSoftOperatorLimit

/-! # Removing angular truncations from both sides of the Fisher inequality -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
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

theorem law_limit (hr : RateLimit b γ rates) (hm : Measurable P)
    (hi : Integrable P (full b γ).law) :
    Tendsto (fun n => ∫ x, P x ∂(rates n).law) atTop (𝓝 (∫ x, P x ∂(full b γ).law)) := by
  have hj : Integrable (fun x => full b γ x * P x) events :=
    (full b γ).pair.law_integrable.mp hi
  change Tendsto (fun n => ∫ x, P x ∂(rates n).pair.law) atTop
    (𝓝 (∫ x, P x ∂(full b γ).pair.law))
  simp_rw [Jump.law_integral]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((rates n).measurable.mul hm).aestronglyMeasurable) hj.norm
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (hr.pointwise x).mul_const _)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg ((rates n).pair.nonneg _),
    Real.norm_of_nonneg ((full b γ).nonneg _)]
  exact mul_le_mul_of_nonneg_right (hr.below n x) (norm_nonneg _)

theorem test_limit {kernels : ℕ → Angular}
    (hr : RateLimit b γ (fun n => full (kernels n) γ))
    (ht : QuadraticTest ψ K) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hc : ∀ n, (kernels n).Cutoff) (hγ : VerySoft γ) :
    Tendsto (fun n => ∫ v, ψ v * Q (full (kernels n) γ) f f v) atTop
      (𝓝 (∫ v, ψ v * softQ b γ f v)) := by
  simp_rw [← softQ_cutoff (hc _) hf.density hf.continuous]
  have hi := energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  have hm := hf.continuous.measurable
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (ht.measurable.mul ((measurable_angularProjection hm _).mul hm)).aestronglyMeasurable)
    (hi.const_mul K) (fun n => ae_of_all _ fun v =>
      ht.majorant (flux_majorant hf hb hγ (hr.below n) v)) (ae_of_all _ fun v => ?_)
  have hh := hr.soft hb hγ (seq := fun _ => f) (fun _ => hf) (fun _ => tendsto_const_nhds) v
  simp_rw [Decay.collision_self _ _ hf.density] at hh
  exact hh.const_mul _

end Fisher

end FengWangKac.Boltzmann
