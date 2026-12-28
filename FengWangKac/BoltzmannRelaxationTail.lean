import FengWangKac.BoltzmannRelaxationWindow

/-! # A uniform estimate for the mass of the energy-weighted tails -/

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

def distance (f g : Velocity → ℝ) (v : Velocity) := linearEnergy v * |f v - g v|

theorem distance_int {f g : Velocity → ℝ} (hf : Integrable (weight 3 f))
    (hg : Integrable (weight 3 g)) (hm : AEStronglyMeasurable f volume)
    (hn : AEStronglyMeasurable g volume) : Integrable (distance f g) := by
  have he : Continuous linearEnergy := by unfold linearEnergy; fun_prop
  refine (hf.sub hg).norm.mono' (he.aestronglyMeasurable.mul (hm.sub hn).norm) ?_
  filter_upwards with v
  simp only [Real.norm_eq_abs,Pi.sub_apply,distance,weight,← mul_sub,abs_mul,abs_abs,
    abs_of_pos (linearEnergy_pos _),abs_of_pos (pow_pos (bracket_pos v) 3)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  change 1+‖v‖^2 ≤ bracket v^3
  rw [← bracket_sq]
  exact pow_le_pow_right₀ (bracket_ge_one v) (by decide)

theorem Tight.measurable (h : Tight seq f C K) : AEStronglyMeasurable f volume :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h.continuous n).aestronglyMeasurable)
    (ae_of_all _ h.limit)

theorem Tight.integrable (h : Tight seq f C K) (n : ℕ) : Integrable (distance (seq n) f) :=
  distance_int (h.third n).integrable h.expected.integrable
    (h.continuous n).aestronglyMeasurable h.measurable

theorem Tight.window_int (h : Tight seq f C K) (hε : 0 < ε) (n : ℕ) :
    Integrable (fun v => window ε v * |seq n v - f v|) := by
  refine (h.integrable n).mono'
    ((window_continuous ε).aestronglyMeasurable.mul
      ((h.continuous n).aestronglyMeasurable.sub h.measurable).norm) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (window_nonneg _ _) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (mul_nonneg hε.le
    (pow_nonneg (bracket_pos v).le _))) (linearEnergy_pos v).le) (abs_nonneg _)

theorem tail_bound (hf : 0 ≤ f v) (hg : 0 ≤ g v) (hε : 0 ≤ ε) :
    distance f g v ≤ window ε v * |f v-g v| + ε*(weight 3 f v + weight 3 g v) := by
  have he := mul_le_mul_of_nonneg_right (le_max_left (linearEnergy v-ε*bracket v^3) 0)
    (abs_nonneg (f v-g v))
  have hh : |f v-g v| ≤ f v + g v := abs_le.mpr ⟨by linarith only [hf],by linarith only [hg]⟩
  unfold window distance weight
  linarith only [he,mul_le_mul_of_nonneg_left hh (mul_nonneg hε (pow_nonneg (bracket_pos v).le 3))]

end Relaxation

end FengWangKac.Boltzmann
