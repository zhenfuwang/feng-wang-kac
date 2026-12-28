import FengWangKac.BoltzmannRelaxationRotation

/-! # Almost invariance for every fixed rotation of relative velocity -/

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
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

def rotatedGap (U : Orthogonal) (f : Velocity → ℝ) (p : Pair) :=
  |product f f (turnPair U p) - product f f p|

theorem gap_integrable (hf : PositiveDensity f) (U : Orthogonal) :
    Integrable (rotatedGap U f) := by
  have hi : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  exact (((turn_preserves U).integrable_comp_of_integrable hi).sub hi).abs

theorem gap_bound (U : Orthogonal) (f : Velocity → ℝ) (p : Pair) (σ : Direction) :
    rotatedGap U f p ≤ discrepancy f (turnPair U p,σ) + discrepancy f (p,σ) := by
  simp only [rotatedGap,discrepancy,mass,before_reverse]
  simp only [after,before,turn_outgoing]
  rw [abs_sub_comm (product f f (outgoing p σ)) (product f f (turnPair U p))]
  exact abs_sub_le _ _ _

theorem rotated_mean (hf : PositiveDensity f) (U : Orthogonal) :
    (∫ p, rotatedGap U f p) ≤ 2 * defect f / surface.real univ := by
  have hm := (turn_preserves U).prod (MeasurePreserving.id surface)
  have hi := discrepancy_int hf
  have hj : Integrable (fun x : Event => discrepancy f (turnPair U x.1,x.2)) events :=
    hm.integrable_comp_of_integrable hi
  have he : (∫ x : Event, discrepancy f (turnPair U x.1,x.2) ∂events) = defect f :=
    integral_preserving hm hi.aestronglyMeasurable
  have hh := integral_mono ((gap_integrable hf U).comp_fst surface) (hj.add hi)
    (fun x => gap_bound U f x.1 x.2)
  have hs : 0 < surface.real univ := by rw [surface_mass]; positivity
  rw [le_div_iff₀ hs,mul_comm,two_mul]
  refine (integral_fun_fst (μ := (volume : Measure Pair)) (ν := surface)
    (rotatedGap U f)).symm.trans_le (hh.trans_eq ?_)
  exact (integral_add hj hi).trans (congrArg (· + defect f) he)

end Relaxation

end FengWangKac.Boltzmann
