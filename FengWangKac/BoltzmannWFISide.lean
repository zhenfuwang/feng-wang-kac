import FengWangKac.BoltzmannWFIReversal
import FengWangKac.BoltzmannWFIPayment

/-! # One-sided weighted production with a common angular coefficient -/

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

theorem radial_bound (hγ : VerySoft γ) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) (hp : 0 < speed p) (t : ℝ) :
    2*averageW q₀ * (γ/speed p*t)^2 ≤
      2*common q₀ * (γ/speed p*t)^2 + 54*pairSize p*t^2 := by
  have hi := weight_error q₀
  rw [hr,show pairSize q₀ = pairSize p by rw [pairSize,he,pairSize]] at hi
  have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg (γ/speed p*t))
  have ht : speed p^2 * (γ/speed p*t)^2 = γ^2*t^2 := by
    rw [← mul_pow,← mul_assoc,mul_div_cancel₀ _ hp.ne',mul_pow]
  have hm : γ^2 ≤ 9 := by nlinarith only [hγ.1,hγ.2]
  rw [mul_assoc (3*pairSize p),ht] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hm (mul_nonneg (pairSize_pos p).le (sq_nonneg t))]

def principal (γ : ℝ) (f : Velocity → ℝ) (p q : Pair) :=
  2 * common p * (γ/speed p*defectRatio f p q)^2 -
    common p / 2 * ‖rotation f p - rotation f q‖^2 +
    54 * errorWeight p * defectRatio f p q ^ 2

theorem principal_flip (γ : ℝ) (f : Velocity → ℝ) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) : principal γ f q₀ p = principal γ f p q₀ := by
  unfold principal common errorWeight pairSize
  rw [hr,he,ratio_flip f p q₀,mul_neg,neg_sq,neg_sq,norm_sub_rev]

theorem one_side (hγ : VerySoft γ) (f : Velocity → ℝ)
    (hc : center q₀ = center p) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) (hp : 0 < speed p) :
    oneSide γ f p q₀ ≤ principal γ f p q₀ + 54 * payment f p q₀ := by
  have h₁ := quadratic γ f p q₀
  have h₂ := radial_bound hγ hr he hp (defectRatio f p q₀)
  have h₃ := transport_payment f hc hr he
  have h₄ := slope_bound hγ f hc hr he hp (defectRatio f p q₀)
  have hh : common q₀ = common p := by simp only [common,pairSize,he,hr]
  rw [hh] at h₁ h₂
  rw [principal,errorWeight]
  linarith only [h₁,h₂,h₃,h₄,mul_nonneg (div_nonneg (pairSize_pos p).le hp.le)
    (sq_nonneg (defectRatio f p q₀))]

end Weighted
end Fisher
end FengWangKac.Boltzmann
