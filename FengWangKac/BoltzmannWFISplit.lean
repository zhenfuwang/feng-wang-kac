import FengWangKac.BoltzmannWFIPair

/-! # Separating the change of weight from the Fisher quadratic form -/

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
namespace Weighted

def transportError (f : Velocity → ℝ) (p q : Pair) :=
  (averageW q - averageW p) * scoreSq f p +
  (bias q - bias p) * ⟪difference f p,parallel f p⟫_ℝ +
  bias q * ⟪carry (incoming p) (incoming q) (difference f p) - difference f p,parallel f p⟫_ℝ

def slopeError (f : Velocity → ℝ) (p q : Pair) :=
  (averageW p - averageW q) * component f p +
  (bias p - bias q) * ⟪(incoming p:Velocity),parallel f p⟫_ℝ +
  bias q * ⟪(incoming p:Velocity) - (incoming q:Velocity),parallel f p⟫_ℝ

theorem slope_split (f : Velocity → ℝ) (p q : Pair) :
    pairSlope f p - pairSlope f q =
      averageW q * (component f p - component f q) +
      bias q * ⟪(incoming q:Velocity),parallel f p - parallel f q⟫_ℝ + slopeError f p q := by
  unfold slopeError pairSlope
  rw [inner_sub_left,inner_sub_right]
  ring

theorem cross_split (f : Velocity → ℝ) (p q : Pair) :
    ⟪(incoming q:Velocity),parallel f p - parallel f q⟫_ℝ * (component f p - component f q) +
    ⟪cross (incoming q) (parallel f p - parallel f q),rotation f p - rotation f q⟫_ℝ =
    ⟪carry (incoming p) (incoming q) (difference f p) - difference f q,
      parallel f p - parallel f q⟫_ℝ := by
  let v := parallel f p - parallel f q
  have hh := carry_dot (incoming q) (incoming q) (difference f q) v
  rw [carry_same] at hh
  unfold component rotation
  rw [inner_sub_left,inner_sub_right (cross _ _),carry_dot,hh]
  rw [real_inner_comm (cross (incoming p) (difference f p)),
    real_inner_comm (cross (incoming q) (difference f q))]
  unfold v
  ring

theorem pair_split (f : Velocity → ℝ) (p q : Pair) :
    pairingW f q p - pairInfo f p - pairInfo f q =
    -(averageW q/2)*(‖parallel f p - parallel f q‖^2 +
      ‖rotation f p - rotation f q‖^2 + (component f p - component f q)^2) -
    bias q*(⟪(incoming q:Velocity),parallel f p - parallel f q⟫_ℝ *
      (component f p - component f q) +
      ⟪cross (incoming q) (parallel f p - parallel f q),rotation f p - rotation f q⟫_ℝ) +
    transportError f p q := by
  have he := channel_difference f q p
  rw [pairingW,pairInfo_eq,pairInfo_eq,cross_split,transportError]
  simp only [inner_sub_left,inner_sub_right,scoreSq]
  linarith only [congrArg (fun t => averageW q * t) he]

end Weighted
end Fisher
end FengWangKac.Boltzmann
