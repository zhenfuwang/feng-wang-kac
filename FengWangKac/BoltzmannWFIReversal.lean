import FengWangKac.BoltzmannWFISplit

/-! # Weighted exchange of the incoming and outgoing pairs -/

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

def defectRatio (f : Velocity → ℝ) (p q : Pair) :=
  (product f f q - product f f p) / (product f f q + product f f p)

def oneSide (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :=
  pairingW f q p - pairInfo f p - pairInfo f q +
    2*(γ/speed p * defectRatio f p q)*(pairSlope f p - pairSlope f q)

theorem ratio_cancel (hf : PositiveDensity f) (p q : Pair) :
    (product f f p + product f f q) * defectRatio f p q =
      product f f q - product f f p := by
  have hh := add_pos (product_pos hf q) (product_pos hf p)
  rw [defectRatio,add_comm (product f f p),mul_div_cancel₀ _ hh.ne']

theorem ratio_flip (f : Velocity → ℝ) (p q : Pair) :
    defectRatio f q p = -defectRatio f p q := by
  rw [defectRatio,defectRatio,← neg_div,neg_sub,add_comm]

theorem ratio_sq (hf : PositiveDensity f) (p q : Pair) :
    (product f f p + product f f q) * defectRatio f p q ^ 2 =
      mismatch (product f f p) (product f f q) := by
  have hh := add_pos (product_pos hf p) (product_pos hf q)
  rw [defectRatio,mismatch,add_comm (product f f q),sub_sq_comm]
  field_simp

theorem weighted_reversal (hf : PositiveDensity f) (hr : speed q₀ = speed p) (γ : ℝ) :
    pairWork γ f p q₀ + pairWork γ f q₀ p =
      product f f p * oneSide γ f p q₀ + product f f q₀ * oneSide γ f q₀ p := by
  rw [pairWork,pairWork,oneSide,oneSide,hr,ratio_flip f p q₀]
  linarith only [congrArg (fun z => 2*(γ/speed p)*z*(pairSlope f p-pairSlope f q₀))
    (ratio_cancel hf p q₀)]

theorem quadratic (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :
    oneSide γ f p q ≤
      2*averageW q * (γ/speed p*defectRatio f p q)^2 -
      common q / 2 * ‖rotation f p - rotation f q‖^2 +
      transportError f p q + 2*(γ/speed p*defectRatio f p q)*slopeError f p q := by
  rw [oneSide,pair_split,slope_split]
  linarith only [coupled (averageW_pos q) (weight_matrix q) (common_nonneg q)
    (incoming q) (parallel f p - parallel f q) (rotation f p - rotation f q)
    (component f p - component f q) (γ/speed p*defectRatio f p q)]

end Weighted
end Fisher
end FengWangKac.Boltzmann
