import FengWangKac.BoltzmannWeightedDissGrazing

/-! # A four-event integral estimate with a retained cost -/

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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted

theorem combine {U V Y Z R₀ : Event → ℝ}
    (hu : Integrable U W.law) (hv : Integrable V W.law) (hy : Integrable Y W.law)
    (hz : Integrable Z W.law) (hR : Integrable R₀ W.law)
    (h : ∀ x, (U x + U (exchange x)) + (U (reversal x) + U (exchange (reversal x))) + R₀ x ≤
      2 * V x + 108 * Y x + 54 * (Z x + Z (reversal x))) :
    4 * (∫ x, U x ∂W.law) + (∫ x, R₀ x ∂W.law) ≤ 2 * (∫ x, V x ∂W.law) + 108 * (∫ x, Y x ∂W.law) +
      108 * (∫ x, Z x ∂W.law) := by
  have he : Integrable (fun x => U (exchange x)) W.law :=
    W.exchange_preserving.integrable_comp_of_integrable hu
  have hr (P : Event → ℝ) (hp : Integrable P W.law) :
      Integrable (fun x => P (reversal x)) W.law :=
    W.reverse_preserving.integrable_comp_of_integrable hp
  have hd := hr Z hz
  have hh := integral_mono (((hu.add he).add ((hr U hu).add (hr _ he))).add hR)
    (((hv.const_mul 2).add (hy.const_mul 108)).add ((hz.add hd).const_mul 54)) h
  erw [integral_add ((hu.add he).add ((hr U hu).add (hr _ he))) hR,
    integral_add (hu.add he) ((hr U hu).add (hr _ he)),integral_add hu he,
    integral_add (hr U hu) (hr _ he),integral_add ((hv.const_mul 2).add (hy.const_mul 108))
    ((hz.add hd).const_mul 54),integral_add (hv.const_mul 2) (hy.const_mul 108),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hz hd,
    W.reverse_preserving.integral_comp' U,W.reverse_preserving.integral_comp' Z,
    W.reverse_preserving.integral_comp' (fun x => U (exchange x)),
    W.exchange_preserving.integral_comp'] at hh
  linarith only [hh]

theorem integrate (hf : PositiveDensity f) (hγ : VerySoft γ)
    (hi : Integrable (fun x => weight j₀ (before x).1 * variation γ f x) W.law)
    (hj : Integrable (fun x => floorWeight j₀ (before x) * balance γ f x) W.law)
    (hm : Integrable (mismatchCost f (penalty j₀)) W.law)
    (hc : Integrable (baseError j₀ f) W.law)
    (hr : Integrable (cost j₀ f) W.law) :
    4 * (∫ x, weight j₀ (before x).1 * variation γ f x ∂W.law) +
    (∫ x, cost j₀ f x ∂W.law) ≤
    2 * (∫ x, floorWeight j₀ (before x) * balance γ f x ∂W.law) +
    108 * (∫ x, mismatchCost f (penalty j₀) x ∂W.law) +
    108 * (∫ x, baseError j₀ f x ∂W.law) := by
  exact combine hi hj hm hc hr (quartet j₀ hf hγ)

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
