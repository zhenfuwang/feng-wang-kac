import FengWangKac.BoltzmannFisherSlices
import FengWangKac.BoltzmannFisherProduction

/-! # Differentiating a fixed quadratic test along the full equation -/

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

def momentTest (ψ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  ∫ v, ψ v * u t v

def drift (ψ : Velocity → ℝ) (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  ∫ v, ψ v * softQ b γ (u t) v

def cost (b : Angular) (C a L K : ℝ) :=
  ∫ v, K * (linearEnergy v * bell (fluxConstant L C a b) (a/2/2) v)

theorem test_derivative (hu : Appendix.Classical b γ u T) (hq : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hp : QuadraticTest ψ K) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (momentTest ψ u) (drift ψ b γ u t) t := by
  have hf := hq.slice t (Ioo_subset_Icc_self ht)
  have hm := hf.continuous.measurable
  have hi := energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => ψ v * u r v) (F' := fun r v => ψ v * softQ b γ (u r) v)
    (μ := volume) hε ?_ (hp.integrable hf)
    (hp.measurable.mul ((measurable_angularProjection hm _).mul hm)).aestronglyMeasurable
    ?_ (hi.const_mul K) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (hp.integrable (hq.slice s hs)).aestronglyMeasurable
  · filter_upwards with v s hs
    exact hp.majorant (soft_majorant (hq.slice s (Ioo_subset_Icc_self (he hs))) hb hγ v)
  filter_upwards with v s hs
  rw [← Decay.collision_self _ _ (hq.slice s (Ioo_subset_Icc_self (he hs))).density]
  exact (hu.equation v s (he hs)).const_mul _

theorem drift_bound (hf : LogSlice (u t) c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hp : QuadraticTest ψ K) :
    ‖drift ψ b γ u t‖ ≤ cost b C a L K := by
  have hi := energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  exact norm_integral_le_of_norm_le (hi.const_mul K)
    (ae_of_all _ fun v => hp.majorant (soft_majorant hf hb hγ v))

end Fisher

end FengWangKac.Boltzmann
