import FengWangKac.BoltzmannContinuationAverages

/-! # Polynomial energy weights as tests for the cutoff equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

theorem power_nonneg (n : ℕ) (v : Velocity) : 0 ≤ power n v := pow_nonneg (bracket_pos v).le _

theorem power_continuous (n : ℕ) : Continuous (power n) := by unfold power bracket; fun_prop

theorem power_bell (n : ℕ) (ha : 0 < a) (C : ℝ) : Integrable (fun v => power n v * bell C a v) := by
  have hp := half_pos ha
  have hb : Continuous (bell C a) := by unfold bell; fun_prop
  refine ((gaussian_integrable_velocity hp).const_mul (‖C‖*polynomialPrice (a/2) (2*n))).mono'
    ((power_continuous n).mul hb).aestronglyMeasurable ?_
  filter_upwards with v
  have hv := pow_pos (bracket_pos v) (2*n)
  have he := mul_le_mul_of_nonneg_left (polynomial_bound hp (2*n) v) hv.le
  rw [Decay.tail,mul_left_comm,mul_inv_cancel₀ hv.ne',mul_one] at he
  rw [norm_mul,Real.norm_of_nonneg (power_nonneg n _),bell,norm_mul,
    Real.norm_of_nonneg (exp_pos _).le,power]
  have hi : exp (-a * ‖v‖^2) = exp (-(a/2)*‖v‖^2) * exp (-(a/2)*‖v‖^2) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hi]
  linarith only [mul_le_mul_of_nonneg_left he
    (mul_nonneg (norm_nonneg C) (exp_pos (-(a/2)*‖v‖^2)).le)]

theorem power_cut_limit (n : ℕ) (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Tendsto (fun ε => ∫ v, power n v * Q (cutoff b γ ε) f f v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, power n v * softQ b γ f v)) := by
  have hi := power_bell n (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [eventually_good_cut hb] with ε he
    exact (power_continuous n).aestronglyMeasurable.mul
      (Q_integrable (he.part hγ).bounded hf.density.integrable hf.density.integrable).aestronglyMeasurable
  · filter_upwards [eventually_good_cut hb] with ε he
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (power_nonneg n _)]
    exact mul_le_mul_of_nonneg_left (cut_majorant hf he hγ v) (power_nonneg n _)
  exact ae_of_all _ fun v => (Packets.cutoff_Q_limit hf hb hγ v).const_mul _

end Continuation

end FengWangKac.Boltzmann
