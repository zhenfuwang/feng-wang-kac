import FengWangKac.BoltzmannPowerWeightEstimate

/-! # Paying the radial commutator with one inverse power of the relative speed -/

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

def payment (f : Velocity → ℝ) (p q : Pair) :=
  margin j₀ p * scoreSq f p * chord p q

def penalty (p : Pair) := allowance j₀ p / speed p

theorem penalty_nonneg (p : Pair) : 0 ≤ penalty j₀ p :=
  div_nonneg (allowance_pos _ _).le (speed_nonneg _)

theorem payment_nonneg (f : Velocity → ℝ) (p q : Pair) : 0 ≤ payment j₀ f p q :=
  mul_nonneg (mul_nonneg (margin_nonneg j₀ _) (scoreSq_nonneg _ _)) (norm_nonneg _)

theorem transport_payment (f : Velocity → ℝ) (hc : center q₀ = center p)
    (hr : speed q₀ = speed p) (he : energy q₀ = energy p) :
    transportError j₀ f p q₀ ≤ 9 * payment j₀ f p q₀ := by
  refine (le_abs_self _).trans ((transport_size j₀ f hc hr he).trans_eq ?_)
  unfold payment
  ring

theorem split_price (hp : 0 < r) (t y : ℝ) : 2*t*y ≤ 1/r*t^2 + r*y^2 := by
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,mul_right_comm (1/r),div_mul_cancel₀ _ hp.ne']
  linarith only [sq_nonneg (t-r*y)]

theorem slope_bound (hγ : VerySoft γ) (f : Velocity → ℝ) (hc : center q₀ = center p)
    (hr : speed q₀ = speed p) (he : energy q₀ = energy p) (hp : 0 < speed p) (t : ℝ) :
    2 * (γ/speed p*t) * slopeError j₀ f p q₀ ≤
      18 * (penalty j₀ p * t^2 + payment j₀ f p q₀) := by
  have h₀ : 0 ≤ chord p q₀ := norm_nonneg _
  have hh := slope_size j₀ f hc hr he
  have hm : |γ| ≤ 3 := abs_le.mpr ⟨hγ.1.le,by linarith only [hγ.2]⟩
  have hi : |γ/speed p*t| ≤ 3 / speed p * |t| := by
    rw [abs_mul,abs_div,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm hp.le) (abs_nonneg _)
  have hj := mul_le_mul hi hh (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hj
  have ht := (le_abs_self _).trans hj
  have hy := split_price hp |t| (size f p)
  rw [sq_abs] at hy
  have hz := mul_le_mul_of_nonneg_right hy h₀
  have h₁ := mul_le_mul_of_nonneg_right (chord_le p q₀)
    (show 0 ≤ 1/speed p*t^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (size_sq f p)
    (show 0 ≤ speed p * chord p q₀ by positivity)
  have h₃ : 3 / speed p * |t| * (3 * margin j₀ p * chord p q₀ * size f p) =
      9 * allowance j₀ p * |t| * chord p q₀ * size f p := by
    unfold margin
    field_simp
    ring
  rw [h₃] at ht
  have h₄ : 2 * |t| * size f p * chord p q₀ ≤
      2 * (1/speed p*t^2 + speed p*scoreSq f p*chord p q₀) := by
    linarith only [hz,h₁,h₂]
  unfold payment penalty margin
  rw [div_eq_mul_one_div (allowance j₀ p)]
  linarith only [ht,mul_le_mul_of_nonneg_left h₄ (allowance_pos j₀ p).le]

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
