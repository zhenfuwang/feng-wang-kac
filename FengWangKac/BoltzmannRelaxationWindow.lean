import FengWangKac.BoltzmannRelaxationTight

/-! # A compact window for upgrading pointwise to energy-weighted convergence -/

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

def window (ε : ℝ) (v : Velocity) := max (linearEnergy v - ε*bracket v^3) 0

theorem window_nonneg (ε : ℝ) (v : Velocity) : 0 ≤ window ε v := le_max_right _ _

theorem window_continuous (ε : ℝ) : Continuous (window ε) := by
  unfold window linearEnergy bracket
  fun_prop

theorem window_integrable (hε : 0 < ε) : Integrable (window ε) := by
  apply (window_continuous ε).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/ε))
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! he
  have hh := (div_lt_iff₀ hε).mp (he.trans_le (norm_le_bracket v))
  have hs : linearEnergy v ≤ ε*bracket v^3 := by
    change 1+‖v‖^2 ≤ _
    rw [← bracket_sq]
    linarith only [mul_le_mul_of_nonneg_left hh.le (sq_nonneg (bracket v))]
  exact hv (max_eq_right (sub_nonpos.mpr hs))

theorem Tight.window_limit (h : Tight seq f C K) (hε : 0 < ε) :
    Tendsto (fun n => ∫ v, window ε v * |seq n v - f v|) atTop (𝓝 0) := by
  have hc : AEStronglyMeasurable f volume := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (h.continuous n).aestronglyMeasurable) (ae_of_all _ h.limit)
  rw [← integral_zero Velocity ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (window_continuous ε).aestronglyMeasurable.mul
      ((h.continuous n).aestronglyMeasurable.sub hc).norm)
    ((window_integrable hε).mul_const (C+C)) (fun n => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (window_nonneg _ _),Real.norm_of_nonneg (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h.bounded n v) (h.bound v)))
      (window_nonneg _ _)
  simpa using (((h.limit v).sub_const (f v)).abs.const_mul (window ε v))

end Relaxation

end FengWangKac.Boltzmann
