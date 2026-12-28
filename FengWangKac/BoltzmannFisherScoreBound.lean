import FengWangKac.BoltzmannFisherSymmetrization

/-! # Pointwise controls for the incoming score and transported gain -/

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

theorem score_norm (f : Velocity → ℝ) (v : Velocity) :
    ‖logGradient f v‖ = ‖fderiv ℝ (logDensity f) v‖ :=
  representative_norm _

theorem score_bound (hf : LogControl f L) (v : Velocity) :
    ‖logGradient f v‖ ≤ L * linearEnergy v := by
  rw [score_norm]
  refine (hf.first v).trans (mul_le_mul_of_nonneg_left ?_ hf.nonneg)
  change bracket v ≤ 1+‖v‖^2
  rw [← bracket_sq]
  nlinarith only [bracket_ge_one v]

theorem score_square (hf : LogControl f L) (v : Velocity) :
    ‖logGradient f v‖^2 ≤ L^2 * linearEnergy v := by
  rw [score_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hf.first v) 2).trans_eq
    (by rw [mul_pow,bracket_sq]; rfl)

theorem score_left (hf : LogControl f L) (p : Pair) :
    ‖logGradient f p.1‖ ≤ L*pairSize p :=
  (score_bound hf _).trans (mul_le_mul_of_nonneg_left (pairSize_left p) hf.nonneg)

theorem score_right (hf : LogControl f L) (p : Pair) :
    ‖logGradient f p.2‖ ≤ L*pairSize p :=
  (score_bound hf _).trans (mul_le_mul_of_nonneg_left (pairSize_right p) hf.nonneg)

theorem transported_bound (hf : LogControl f L) (p : Pair) (e : Direction) :
    ‖parallel f p + carry (incoming p) e (difference f p)‖ ≤ 8*L*pairSize p := by
  have h₁ := (norm_add_le _ _).trans (add_le_add (score_left hf p) (score_right hf p))
  have h₂ := (norm_sub_le _ _).trans (add_le_add (score_left hf p) (score_right hf p))
  have h₃ := (carry_bound (incoming p) e (difference f p)).trans
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

end Fisher

end FengWangKac.Boltzmann
