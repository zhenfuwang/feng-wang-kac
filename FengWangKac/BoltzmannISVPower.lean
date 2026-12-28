import FengWangKac.BoltzmannISVWeights

/-! # Radial factorization and the logarithmic derivative of a power -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ISV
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

def radial (γ r : ℝ) := (2*r) ^ γ

theorem factor (γ r : ℝ) : radial γ (r/2) = r ^ γ := by
  rw [radial,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem radial_derivative (γ : ℝ) (hr : 0 < r) :
    HasDerivAt (radial γ) (γ * radial γ r / r) r := by
  have hp : 0 < 2*r := by positivity
  have he := ((hasDerivAt_id' r).const_mul 2).rpow_const (p := γ) (Or.inl hp.ne')
  refine he.congr_deriv ?_
  rw [rpow_sub_one hp.ne',radial]
  field_simp

theorem logarithmic_ratio (γ : ℝ) (hr : 0 < r) :
    r * |deriv (radial γ) r| / radial γ r = |γ| := by
  have hp : 0 < radial γ r := Real.rpow_pos_of_pos (by positivity : 0 < 2*r) _
  rw [(radial_derivative γ hr).deriv,abs_div,abs_mul,abs_of_pos hr,abs_of_pos hp]
  field_simp

theorem Criterion.condition (h : Criterion b γ ν₀ Λ) (hr : 0 < r) :
    r * |deriv (radial γ) r| / radial γ r ≤ 2 * √Λ :=
  (logarithmic_ratio γ hr).trans_le h.power

end ISV

end FengWangKac.Boltzmann
