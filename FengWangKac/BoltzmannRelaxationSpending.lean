import FengWangKac.BoltzmannRelaxationDefect

/-! # The third moment pays for the loss of relative speed weights -/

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

theorem mass_one (hf : PositiveDensity f) : (∫ p, product f f p) = 1 := by
  refine (integral_prod_mul f f).trans ?_
  rw [hf.mass,one_mul]

theorem discrepancy_int (hf : PositiveDensity f) : Integrable (discrepancy f) events := by
  have hp : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have hm : Integrable (mass f) events := hp.comp_fst surface
  exact ((reversal_preserving.integrable_comp_of_integrable hm).sub hm).abs

theorem comp_mean (hf : LogSlice f c C a A L) (hM : moment 3 f ≤ M) :
    Expected volume (fun p => compensation p * product f f p) (18*M) := by
  obtain ⟨hi,he⟩ := first_moment hf
  have hu : Expected volume (both (product (weight 3 f) f)) (2*M) :=
    ⟨hi,he.trans_le (mul_le_mul_of_nonneg_left hM zero_le_two)⟩
  have hm : Measurable (product f f) :=
    (hf.continuous.measurable.comp measurable_fst).mul (hf.continuous.measurable.comp measurable_snd)
  refine ((hu.scale (by norm_num : (0:ℝ) ≤ 9)).trans (show 9*(2*M) ≤ 18*M by linarith)).mono
    ((measurable_const.add (continuous_speed.measurable.pow_const (3:ℕ))).mul hm)
    (fun p => mul_nonneg (comp_pos _).le (product_pos hf.density _).le) (fun p => ?_)
  refine (mul_le_mul_of_nonneg_right (comp_bound p) (product_pos hf.density p).le).trans_eq ?_
  simp only [both,product,weight,Prod.fst_swap,Prod.snd_swap]
  ring

theorem comp_events (hf : LogSlice f c C a A L) (hM : moment 3 f ≤ M) :
    Expected events (fun x => compensation x.1 * mass f x) (surface.real univ * (18*M)) := by
  have hi := comp_mean hf hM
  refine ⟨hi.integrable.comp_fst surface,?_⟩
  refine (integral_fun_fst (μ := (volume : Measure Pair)) (ν := surface)
    (fun p => compensation p * product f f p)).trans_le ?_
  exact mul_le_mul_of_nonneg_left hi.le measureReal_nonneg

end Relaxation

end FengWangKac.Boltzmann
