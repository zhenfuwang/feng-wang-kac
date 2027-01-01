import FengWangKac.BoltzmannWeightedDissLeg

/-! # A one-sided bound retaining the weighted gradient increments -/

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

def gain (f : Velocity → ℝ) (p q : Pair) :=
  floorWeight j₀ q / 2 * ‖parallel f p - parallel f q‖^2 +
  surplus j₀ q / 4 * ‖increment f p q‖^2

theorem gain_nonneg (f : Velocity → ℝ) (p q : Pair) : 0 ≤ gain j₀ f p q := by
  have := floor_nonneg j₀ q
  have := (surplus_bounds j₀ q).1
  unfold gain
  positivity

theorem radial_extra (hγ : VerySoft γ) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) (hp : 0 < speed p) (t : ℝ) :
    surplus j₀ q₀ * (γ/speed p*t)^2 ≤ 18*penalty j₀ p*t^2 := by
  have hi := (surplus_bounds j₀ q₀).2
  rw [show margin j₀ q₀ = margin j₀ p by simp only [margin,allowance,pairSize,he,hr]] at hi
  have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg (γ/speed p*t))
  have ht : margin j₀ p * (γ/speed p*t)^2 = γ^2*(penalty j₀ p*t^2) := by
    unfold margin penalty
    field_simp
  have hm : γ^2 ≤ 9 := by nlinarith only [hγ.1,hγ.2]
  rw [mul_assoc (2:ℝ) (margin j₀ p),ht] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hm (mul_nonneg (penalty_nonneg j₀ p) (sq_nonneg t))]

theorem quadratic_gain (γ : ℝ) (f : Velocity → ℝ) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) :
    oneSide j₀ γ f p q₀ + gain j₀ f p q₀ ≤
      (2*meanWeight j₀ q₀ + surplus j₀ q₀) * (γ/speed p*defectRatio f p q₀)^2 -
      floorWeight j₀ q₀ / 2 * ‖rotation f p - rotation f q₀‖^2 +
      transportError j₀ f p q₀ + 2*(γ/speed p*defectRatio f p q₀)*slopeError j₀ f p q₀ +
      payment j₀ f p q₀ := by
  rw [oneSide,(pair_split j₀),(slope_split j₀),gain]
  have h := channels j₀ q₀ (incoming q₀) (parallel f p - parallel f q₀)
    (rotation f p - rotation f q₀) (component f p - component f q₀)
    (γ/speed p*defectRatio f p q₀)
  have h' := mul_le_mul_of_nonneg_left (recover f p q₀) (div_nonneg
    (surplus_bounds j₀ q₀).1 (by norm_num : (0:ℝ) ≤ 8))
  linarith only [h,h',chord_payment j₀ f hr he]

theorem side (hγ : VerySoft γ) (f : Velocity → ℝ)
    (hc : center q₀ = center p) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) (hp : 0 < speed p) :
    oneSide j₀ γ f p q₀ + gain j₀ f p q₀ ≤ principal j₀ γ f p q₀ +
      54 * penalty j₀ p * defectRatio f p q₀ ^ 2 + 54 * payment j₀ f p q₀ := by
  have h₁ := quadratic_gain j₀ γ f hr he
  have h₂ := radial_bound j₀ hγ hr he hp (defectRatio f p q₀)
  have h₃ := transport_payment j₀ f hc hr he
  have h₄ := slope_bound j₀ hγ f hc hr he hp (defectRatio f p q₀)
  have h₅ := radial_extra j₀ hγ hr he hp (defectRatio f p q₀)
  have hh : floorWeight j₀ q₀ = floorWeight j₀ p := by
    simp only [floorWeight,midpoint,margin,allowance,pairSize,he,hr]
  rw [hh] at h₁ h₂
  rw [principal]
  linarith only [h₁,h₂,h₃,h₄,h₅,payment_nonneg j₀ f p q₀,
    mul_nonneg (penalty_nonneg j₀ p) (sq_nonneg (defectRatio f p q₀))]

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
