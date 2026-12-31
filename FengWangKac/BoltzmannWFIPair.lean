import FengWangKac.BoltzmannWFIWeights

/-! # Splitting weighted Fisher production among the two incoming particles -/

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

def scoreSq (f : Velocity → ℝ) (p : Pair) :=
  ‖logGradient f p.1‖^2 + ‖logGradient f p.2‖^2

def pairInfo (f : Velocity → ℝ) (p : Pair) :=
  weight p.1 * ‖logGradient f p.1‖^2 + weight p.2 * ‖logGradient f p.2‖^2

def pairSlope (f : Velocity → ℝ) (p : Pair) :=
  averageW p * component f p + bias p * ⟪(incoming p:Velocity),parallel f p⟫_ℝ

def pairingW (f : Velocity → ℝ) (p q : Pair) :=
  averageW p * pairing f p q + bias p * (⟪difference f p,parallel f q⟫_ℝ +
    ⟪carry (incoming q) (incoming p) (difference f q),parallel f p⟫_ℝ)

theorem pairInfo_eq (f : Velocity → ℝ) (p : Pair) :
    pairInfo f p = averageW p * scoreSq f p + bias p * ⟪difference f p,parallel f p⟫_ℝ := by
  rw [difference,parallel,inner_sub_left,inner_add_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (logGradient f p.2)]
  unfold pairInfo scoreSq averageW bias
  ring

theorem pairSlope_eq (f : Velocity → ℝ) (p : Pair) :
    pairSlope f p = weight p.1 * ⟪(incoming p:Velocity),logGradient f p.1⟫_ℝ -
      weight p.2 * ⟪(incoming p:Velocity),logGradient f p.2⟫_ℝ := by
  unfold pairSlope averageW component difference bias parallel
  rw [inner_add_right,inner_sub_right]
  ring

theorem pairingW_eq (f : Velocity → ℝ) (p q : Pair) :
    pairingW f p q = weight p.1 * ⟪parallel f q +
      carry (incoming q) (incoming p) (difference f q),logGradient f p.1⟫_ℝ +
      weight p.2 * ⟪parallel f q - carry (incoming q) (incoming p) (difference f q),
        logGradient f p.2⟫_ℝ := by
  rw [pairingW,← pairing_formula,real_inner_comm (parallel f q) (difference f p)]
  unfold averageW bias parallel difference
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]
  ring

def pairWork (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :=
  product f f q * pairingW f p q - (product f f p + product f f q) * pairInfo f p +
    2*(γ/speed p)*(product f f q - product f f p) * pairSlope f p

theorem exchange_weighted (γ : ℝ) (f : Velocity → ℝ) (hp : speed p ≠ 0) (hq : speed q₀ ≠ 0) :
    weight p.1 * work γ f p q₀ + weight p.2 * work γ f p.swap q₀.swap = pairWork γ f p q₀ := by
  have hm (p : Pair) : product f f p.swap = product f f p := mul_comm _ _
  have hd : difference f q₀.swap = -difference f q₀ := (neg_sub _ _).symm
  have ha : parallel f q₀.swap = parallel f q₀ := add_comm _ _
  rw [work_expand,work_expand,hm,hm,ha,hd,incoming_swap hp,incoming_swap hq,
    carry_neg,← sub_eq_add_neg,speed_swap,Prod.fst_swap,pairWork,pairingW_eq,pairSlope_eq,pairInfo]
  rw [show ((-incoming p:Direction):Velocity) = -(incoming p:Velocity) from rfl,inner_neg_left]
  ring

end Weighted
end Fisher
end FengWangKac.Boltzmann
