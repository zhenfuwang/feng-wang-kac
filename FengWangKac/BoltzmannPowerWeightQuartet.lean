import FengWangKac.BoltzmannPowerWeightSide

/-! # The weighted four-event inequality and its integral -/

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

def baseError (f : Velocity → ℝ) (x : Event) :=
  allowance j₀ (before x) * speed (before x) * product f f (before x) *
    (‖logGradient f (before x).1‖^2 + ‖logGradient f (before x).2‖^2) *
    ‖(incoming (before x) : Velocity) - (x.2 : Velocity)‖

def total (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  weight j₀ (before x).1 * variation γ f x +
    weight j₀ (before (exchange x)).1 * variation γ f (exchange x)

theorem total_def (γ : ℝ) (f : Velocity → ℝ) (x : Event) :
    total j₀ γ f x = weight j₀ (before x).1 * work γ f (before x) (after x) +
      weight j₀ (before x).2 * work γ f (before x).swap (after x).swap := by
  rw [total,variation,variation,before_exchange,after_exchange]
  rfl

theorem principal_eq (hf : PositiveDensity f) (γ : ℝ) (x : Event) :
    (product f f (before x) + product f f (after x)) * principal j₀ γ f (before x) (after x) =
    2 * (floorWeight j₀ (before x) * balance γ f x) + 54 * mismatchCost f (penalty j₀) x := by
  rw [principal,mul_pow,balance,remainder,dissipation,mismatchCost]
  change _ = 2 * (floorWeight j₀ (before x) * ((γ / speed (before x))^2 *
    mismatch (product f f (before x)) (product f f (after x)) -
    (product f f (before x)+product f f (after x))/4 *
      ‖rotation f (before x) - rotation f (after x)‖^2)) + _
  rw [← ratio_sq hf (before x) (after x)]
  ring

theorem payment_eq (f : Velocity → ℝ) (x : Event) :
    product f f (before x) * payment j₀ f (before x) (after x) = baseError j₀ f x := by
  by_cases hp : speed x.1 = 0
  · simp [payment,margin,baseError,before,hp]
  unfold payment margin chord scoreSq baseError
  rw [after,incoming_outgoing hp,before]
  ring

theorem quartet (hf : PositiveDensity f) (hγ : VerySoft γ) (x : Event) :
    total j₀ γ f x + total j₀ γ f (reversal x) ≤ 2 * (floorWeight j₀ (before x) * balance γ f x) +
      54 * mismatchCost f (penalty j₀) x + 54 * (baseError j₀ f x + baseError j₀ f (reversal x)) := by
  have hi := payment_eq j₀ f (reversal x)
  rw [before_reverse,after_reverse] at hi
  rw [(total_def j₀),(total_def j₀),before_reverse,after_reverse,
    ← payment_eq j₀ f x,← hi,← principal_eq j₀ hf]
  have hr : speed (after x) = speed (before x) := speed_outgoing _ _
  by_cases h : speed (before x) = 0
  · have he : after x = before x := unchanged (sub_eq_zero.mp (norm_eq_zero.mp h)) _
    simp [he,work_self,principal,defectRatio,payment,margin,h]
  have hc : center (after x) = center (before x) := center_outgoing _ _
  have he : energy (after x) = energy (before x) := energy_outgoing _ _
  have h' := hr.trans_ne h
  rw [exchange_weighted j₀ γ f h h',exchange_weighted j₀ γ f h' h,weighted_reversal j₀ hf hr]
  have h₁ := one_side j₀ hγ f hc hr he (lt_of_le_of_ne (speed_nonneg _) (Ne.symm h))
  have h₂ := one_side j₀ hγ f hc.symm hr.symm he.symm (lt_of_le_of_ne (speed_nonneg _) h'.symm)
  rw [principal_flip j₀ γ f hr he] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (product_pos hf (before x)).le,
    mul_le_mul_of_nonneg_left h₂ (product_pos hf (after x)).le]

theorem integrate (hf : PositiveDensity f) (hγ : VerySoft γ)
    (hi : Integrable (fun x => weight j₀ (before x).1 * variation γ f x) W.law)
    (hj : Integrable (fun x => floorWeight j₀ (before x) * balance γ f x) W.law)
    (hm : Integrable (mismatchCost f (penalty j₀)) W.law)
    (hc : Integrable (baseError j₀ f) W.law) :
    4 * (∫ x, weight j₀ (before x).1 * variation γ f x ∂W.law) ≤
    2 * (∫ x, floorWeight j₀ (before x) * balance γ f x ∂W.law) +
    54 * (∫ x, mismatchCost f (penalty j₀) x ∂W.law) +
    108 * (∫ x, baseError j₀ f x ∂W.law) := by
  exact combine hi hj hm hc (quartet j₀ hf hγ)

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
