import FengWangKac.BoltzmannRelaxationAngular

/-! # Using the sixth power as a test for the collision operator -/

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

theorem sixth_nonneg (v : Velocity) : 0 ≤ sixth v := pow_nonneg (bracket_pos v).le _

theorem sixth_continuous : Continuous sixth := by unfold sixth bracket; fun_prop

theorem sixth_bell (ha : 0 < a) (C : ℝ) : Integrable (fun v => sixth v * bell C a v) := by
  have hp := half_pos ha
  have hb : Continuous (bell C a) := by unfold bell; fun_prop
  refine ((gaussian_integrable_velocity hp).const_mul (‖C‖*polynomialPrice (a/2) 6)).mono'
    (sixth_continuous.mul hb).aestronglyMeasurable ?_
  filter_upwards with v
  have hv := pow_pos (bracket_pos v) 6
  have he := mul_le_mul_of_nonneg_left (polynomial_bound hp 6 v) hv.le
  rw [Decay.tail,mul_left_comm,mul_inv_cancel₀ hv.ne',mul_one] at he
  rw [norm_mul,Real.norm_of_nonneg (sixth_nonneg _),bell,norm_mul,
    Real.norm_of_nonneg (exp_pos _).le,sixth]
  have hi : exp (-a * ‖v‖^2) = exp (-(a/2)*‖v‖^2) * exp (-(a/2)*‖v‖^2) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hi]
  linarith only [mul_le_mul_of_nonneg_left he
    (mul_nonneg (norm_nonneg C) (exp_pos (-(a/2)*‖v‖^2)).le)]

theorem sixth_cut_limit (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Tendsto (fun ε => ∫ v, sixth v * Q (cutoff b γ ε) f f v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, sixth v * softQ b γ f v)) := by
  have hi := sixth_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [eventually_good_cut hb] with ε he
    exact sixth_continuous.aestronglyMeasurable.mul
      (Q_integrable (he.part hγ).bounded hf.density.integrable hf.density.integrable).aestronglyMeasurable
  · filter_upwards [eventually_good_cut hb] with ε he
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (sixth_nonneg _)]
    exact mul_le_mul_of_nonneg_left (cut_majorant hf he hγ v) (sixth_nonneg _)
  exact ae_of_all _ fun v => (Packets.cutoff_Q_limit hf hb hγ v).const_mul _

end Relaxation

end FengWangKac.Boltzmann
