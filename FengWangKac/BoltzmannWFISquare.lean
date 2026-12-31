import FengWangKac.BoltzmannHSEwWork

/-! # Completing the coupled center and relative Fisher squares -/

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

/-- A lower bound for the two quadratic forms after eliminating the
mixed term. It allows one coefficient to vanish. -/
theorem scalar_form (hs : 0 < s) (hd : d^2 ≤ s*(s-α)) (x y : ℝ) :
    0 ≤ s*x^2 + 2*d*x*y + (s-α)*y^2 := by
  apply nonneg_of_mul_nonneg_left _ hs
  linarith only [sq_nonneg (s*x + d*y),mul_le_mul_of_nonneg_right hd (sq_nonneg y)]

theorem vector_form (hs : 0 < s) (hd : d^2 ≤ s*(s-α)) (x y : Velocity) :
    0 ≤ s*‖x‖^2 + 2*d*⟪x,y⟫_ℝ + (s-α)*‖y‖^2 := by
  have hi := sq_nonneg ‖s • x + d • y‖
  rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right] at hi
  apply nonneg_of_mul_nonneg_left _ hs
  linarith only [hi,mul_le_mul_of_nonneg_right hd (sq_nonneg ‖y‖)]

theorem coupled (hs : 0 < s) (hd : d^2 ≤ s*(s-α)) (ha : 0 ≤ α)
    (e : Direction) (v w : Velocity) (r t : ℝ) :
    -(s/2)*(‖v‖^2+‖w‖^2+r^2) -
      d*(⟪(e:Velocity),v⟫_ℝ*r + ⟪cross e v,w⟫_ℝ) +
      2*t*(s*r+d*⟪(e:Velocity),v⟫_ℝ) ≤ 2*s*t^2 - α/2 * ‖w‖^2 := by
  have h₁ := scalar_form hs hd ⟪(e:Velocity),v⟫_ℝ (r-2*t)
  have h₂ := vector_form hs hd (cross e v) w
  rw [cross_norm_sq,unit_norm] at h₂
  linarith only [h₁,h₂,mul_nonneg ha (sq_nonneg (r-2*t))]

end Weighted
end Fisher
end FengWangKac.Boltzmann
