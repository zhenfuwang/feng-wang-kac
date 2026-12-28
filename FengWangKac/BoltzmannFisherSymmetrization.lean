import FengWangKac.BoltzmannFisherReversal

/-! # Fisher variation under the two symmetries of a collision law -/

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

def variation (γ : ℝ) (f : Velocity → ℝ) (x : Event) := work γ f (before x) (after x)

def doubleVariation (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  pairedWork γ f (before x) (after x)

def balance (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  remainder γ f x - dissipation f x

theorem double_variation (hi : Integrable (variation γ f) W.law) :
    Integrable (doubleVariation γ f) W.law ∧
      (∫ x, doubleVariation γ f x ∂W.law) = 2 * ∫ x, variation γ f x ∂W.law := by
  have he : doubleVariation γ f = fun x => variation γ f x + variation γ f (exchange x) :=
    funext fun x => (exchange_identity γ f x).symm
  have hj := W.exchange_preserving.integrable_comp_of_integrable hi
  rw [he]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi (show Integrable (fun x => variation γ f (exchange x)) W.law from hj),
    W.exchange_preserving.integral_comp',two_mul]

theorem half_integral {U V : ι → ℝ} {S : ι ≃ᵐ ι} (hs : MeasurePreserving S π₀ π₀)
    (hu : Integrable U π₀) (hv : Integrable V π₀)
    (hle : ∀ z, U z + U (S z) ≤ 2 * V z) :
    (∫ z, U z ∂π₀) ≤ ∫ z, V z ∂π₀ := by
  have hr : Integrable (fun z => U (S z)) π₀ := hs.integrable_comp_of_integrable hu
  have hl : (∫ z, U z + U (S z) ∂π₀) ≤ ∫ z, 2*V z ∂π₀ :=
    integral_mono (hu.add hr) (hv.const_mul _) hle
  rw [integral_add hu hr,hs.integral_comp',integral_const_mul] at hl
  linarith only [hl]

theorem variation_le (hf : PositiveDensity f) (hi : Integrable (variation γ f) W.law)
    (hh : Integrable (balance γ f) W.law) :
    2 * (∫ x, variation γ f x ∂W.law) ≤ ∫ x, balance γ f x ∂W.law := by
  obtain ⟨hd,he⟩ := double_variation hi
  rw [← he]
  refine half_integral W.reverse_preserving hd hh (fun x => ?_)
  rw [doubleVariation,doubleVariation,before_reverse,after_reverse]
  exact reversal_bound γ hf x

end Fisher

end FengWangKac.Boltzmann
