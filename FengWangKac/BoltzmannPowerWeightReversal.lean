import FengWangKac.BoltzmannPowerWeightPair

/-! # Reversal and completion of squares with polynomial coefficients -/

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
open Weighted
variable {X₀ Y₀ : ℝ}

def transportError (f : Velocity → ℝ) (p q : Pair) :=
  (meanWeight j₀ q - meanWeight j₀ p) * scoreSq f p +
  (skew j₀ q - skew j₀ p) * ⟪difference f p,parallel f p⟫_ℝ +
  skew j₀ q * ⟪carry (incoming p) (incoming q) (difference f p) - difference f p,parallel f p⟫_ℝ

def slopeError (f : Velocity → ℝ) (p q : Pair) :=
  (meanWeight j₀ p - meanWeight j₀ q) * component f p +
  (skew j₀ p - skew j₀ q) * ⟪(incoming p:Velocity),parallel f p⟫_ℝ +
  skew j₀ q * ⟪(incoming p:Velocity) - (incoming q:Velocity),parallel f p⟫_ℝ

theorem slope_split (f : Velocity → ℝ) (p q : Pair) :
    pairSlope j₀ f p - pairSlope j₀ f q =
      meanWeight j₀ q * (component f p - component f q) +
      skew j₀ q * ⟪(incoming q:Velocity),parallel f p - parallel f q⟫_ℝ + slopeError j₀ f p q := by
  unfold slopeError pairSlope
  rw [inner_sub_left,inner_sub_right]
  ring

theorem pair_split (f : Velocity → ℝ) (p q : Pair) :
    pairingW j₀ f q p - pairInfo j₀ f p - pairInfo j₀ f q =
    -(meanWeight j₀ q/2)*(‖parallel f p - parallel f q‖^2 +
      ‖rotation f p - rotation f q‖^2 + (component f p - component f q)^2) -
    skew j₀ q*(⟪(incoming q:Velocity),parallel f p - parallel f q⟫_ℝ *
      (component f p - component f q) +
      ⟪cross (incoming q) (parallel f p - parallel f q),rotation f p - rotation f q⟫_ℝ) +
    transportError j₀ f p q := by
  have he := channel_difference f q p
  rw [pairingW,(pairInfo_eq j₀),(pairInfo_eq j₀),cross_split,transportError]
  simp only [inner_sub_left,inner_sub_right,scoreSq]
  linarith only [congrArg (fun t => meanWeight j₀ q * t) he]

def oneSide (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :=
  pairingW j₀ f q p - pairInfo j₀ f p - pairInfo j₀ f q +
    2*(γ/speed p * defectRatio f p q)*(pairSlope j₀ f p - pairSlope j₀ f q)

theorem weighted_reversal (hf : PositiveDensity f) (hr : speed q₀ = speed p) (γ : ℝ) :
    pairWork j₀ γ f p q₀ + pairWork j₀ γ f q₀ p =
      product f f p * oneSide j₀ γ f p q₀ + product f f q₀ * oneSide j₀ γ f q₀ p := by
  rw [pairWork,pairWork,oneSide,oneSide,hr,ratio_flip f p q₀]
  linarith only [congrArg (fun z => 2*(γ/speed p)*z*(pairSlope j₀ f p-pairSlope j₀ f q₀))
    (ratio_cancel hf p q₀)]

theorem quadratic (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :
    oneSide j₀ γ f p q ≤
      2*meanWeight j₀ q * (γ/speed p*defectRatio f p q)^2 -
      floorWeight j₀ q / 2 * ‖rotation f p - rotation f q‖^2 +
      transportError j₀ f p q + 2*(γ/speed p*defectRatio f p q)*slopeError j₀ f p q := by
  rw [oneSide,(pair_split j₀),(slope_split j₀)]
  linarith only [coupled (mean_pos j₀ q) (matrix j₀ q) (floor_nonneg j₀ q)
    (incoming q) (parallel f p - parallel f q) (rotation f p - rotation f q)
    (component f p - component f q) (γ/speed p*defectRatio f p q)]

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
