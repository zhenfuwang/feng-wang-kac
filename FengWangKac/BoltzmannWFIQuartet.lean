import FengWangKac.BoltzmannWFISide

/-! # The four weighted contributions from exchange and collision reversal -/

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

def total (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  weight (before x).1 * variation γ f x +
    weight (before (exchange x)).1 * variation γ f (exchange x)

theorem total_def (γ : ℝ) (f : Velocity → ℝ) (x : Event) :
    total γ f x = weight (before x).1 * work γ f (before x) (after x) +
      weight (before x).2 * work γ f (before x).swap (after x).swap := by
  rw [total,variation,variation,before_exchange,after_exchange]
  rfl

theorem principal_eq (hf : PositiveDensity f) (γ : ℝ) (x : Event) :
    (product f f (before x) + product f f (after x)) * principal γ f (before x) (after x) =
    2 * (common (before x) * balance γ f x) + 54 * mismatchCost f errorWeight x := by
  rw [principal,mul_pow,balance,remainder,dissipation,mismatchCost]
  change _ = 2 * (common (before x) * ((γ / speed (before x))^2 *
    mismatch (product f f (before x)) (product f f (after x)) -
    (product f f (before x)+product f f (after x))/4 *
      ‖rotation f (before x) - rotation f (after x)‖^2)) + _
  rw [← ratio_sq hf (before x) (after x)]
  ring

theorem payment_eq (f : Velocity → ℝ) (x : Event) :
    product f f (before x) * payment f (before x) (after x) = baseError f x := by
  by_cases hp : speed x.1 = 0
  · simp [payment,baseError,before,hp]
  unfold payment chord scoreSq baseError
  rw [after,incoming_outgoing hp,before]
  ring

theorem quartet (hf : PositiveDensity f) (hγ : VerySoft γ) (x : Event) :
    total γ f x + total γ f (reversal x) ≤ 2 * (common (before x) * balance γ f x) +
      54 * mismatchCost f errorWeight x + 54 * (baseError f x + baseError f (reversal x)) := by
  have hi := payment_eq f (reversal x)
  rw [before_reverse,after_reverse] at hi
  rw [total_def,total_def,before_reverse,after_reverse,
    ← payment_eq f x,← hi,← principal_eq hf]
  have hr : speed (after x) = speed (before x) := speed_outgoing _ _
  by_cases h : speed (before x) = 0
  · have he : after x = before x := unchanged (sub_eq_zero.mp (norm_eq_zero.mp h)) _
    simp [he,work_self,principal,defectRatio,payment,h]
  have hc : center (after x) = center (before x) := center_outgoing _ _
  have he : energy (after x) = energy (before x) := energy_outgoing _ _
  have h' := hr.trans_ne h
  rw [exchange_weighted γ f h h',exchange_weighted γ f h' h,weighted_reversal hf hr]
  have h₁ := one_side hγ f hc hr he (lt_of_le_of_ne (speed_nonneg _) (Ne.symm h))
  have h₂ := one_side hγ f hc.symm hr.symm he.symm (lt_of_le_of_ne (speed_nonneg _) h'.symm)
  rw [principal_flip γ f hr he] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (product_pos hf (before x)).le,
    mul_le_mul_of_nonneg_left h₂ (product_pos hf (after x)).le]

end Weighted
end Fisher
end FengWangKac.Boltzmann
