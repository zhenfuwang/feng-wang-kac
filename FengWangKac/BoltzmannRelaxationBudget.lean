import FengWangKac.BoltzmannRelaxationPower

/-! # Paying for comparable energies with a mixed third and second moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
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
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

def charge (X Y U : ℝ) := X^3 * (Y^2 + U^2)

def budget (A R X Y U : ℝ) :=
  2*A*R^3 + 512*(charge X Y U + charge Y X U) - A*(X^3+Y^3)

theorem budget_swap (A R X Y U : ℝ) : budget A R X Y U = budget A R Y X U := by
  unfold budget
  ring

theorem charge_nonneg (hx : 0 ≤ X₀) (Y U : ℝ) : 0 ≤ charge X₀ Y U := by
  unfold charge
  positivity

theorem budget_lower (ha : 0 ≤ A) (hy : 0 ≤ Y₀) (h : Y₀ ≤ X₀) (R U : ℝ) :
    2*A*R^3 + 512 * charge X₀ Y₀ U - 2*A*X₀^3 ≤ budget A R X₀ Y₀ U := by
  unfold budget
  linarith only [charge_nonneg hy X₀ U,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 3) ha]

theorem Threshold.allowance (ht : Threshold γ A R) (ha : 0 ≤ A) (hx : 0 ≤ X₀) :
    2*A*X₀^3 ≤ 2*A*R^3 + 2*X₀^5 := by
  rcases le_total X₀ R with h | h
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 3) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hR := zero_lt_one.trans_le ht.one
  have hx' : A ≤ X₀^2 := ht.coeff.trans (h.trans (le_self_pow₀ (ht.one.trans h) (by decide)))
  linarith only [mul_le_mul_of_nonneg_right hx' (pow_nonneg hx 3),
    show 0 ≤ A*R^3 by positivity]

theorem comparable (hx : 0 ≤ X₀) (h : X₀ ≤ 8*Y₀) (U : ℝ) :
    8 * X₀^4 * U + 2*X₀^5 ≤ 512 * charge X₀ Y₀ U := by
  unfold charge
  have he : 8*X₀*U + 2*X₀^2 ≤ 512*(Y₀^2 + U^2) := by
    linarith only [sq_nonneg (X₀-U),pow_le_pow_left₀ hx h 2,sq_nonneg Y₀,sq_nonneg U]
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hx 3)]

end Relaxation

end FengWangKac.Boltzmann
