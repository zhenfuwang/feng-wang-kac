import FengWangKac.BoltzmannClosePair
import FengWangKac.BoltzmannOuterPower

/-! # A uniform angular square bound for a smooth perturbation of a Maxwellian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}

theorem log_shift (hf : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    |logIncrement f p σ| ≤ softScale m L * ‖shift p σ‖ := by
  rw [logIncrement,hf.ratio_eq,gainRatio,after,before]
  refine (log_fraction_le (hf.pair_lower _) (hf.pair_lower _) (sq_pos_of_pos hf.floor)).trans ?_
  refine (div_le_div_of_nonneg_right (hf.regular.product_shift p σ) (sq_nonneg m)).trans ?_
  rw [softScale,div_mul_eq_mul_div]
  have hp := mul_nonneg (sq_nonneg L) (norm_nonneg (shift p σ))
  exact div_le_div_of_nonneg_right (by linarith only [hp]) (sq_nonneg m)

theorem outer_square (hf : RegularSlice f a m L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    |squareGainLog W f p| ≤ (softScale m L^2/2) * radialFactor γ (speed p) * b.betaTwo := by
  rw [squareGainLog,← Real.norm_eq_abs,← b.second_integral (incoming p),← integral_const_mul]
  refine norm_integral_le_of_norm_le ((b.second_integrable _).const_mul _) (ae_of_all _ ?_)
  intro σ
  have he : |logIncrement f p σ ^ 2| ≤
      softScale m L ^ 2 * speed p^2 / 2 * (1-dot (incoming p) σ) := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (log_shift hf p σ) 2).trans_eq ?_
    rw [mul_pow,shift_square]
    ring
  refine (angular_density_bound hb hw (by positivity) he).trans_eq ?_
  unfold radialFactor
  ring

/-- The pair rate is bounded at zero by cancellation of the first variation.
At infinity the first derivative estimate suffices because the exponent is at most −2. -/
theorem uniform_square (hf : RegularSlice f a m L) (hb : b.Folded)
    (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    squareGainLog W f p ≤ gainConstant m L b.betaTwo := by
  refine (le_abs_self _).trans ?_
  have h₀ := speed_nonneg p
  rcases le_total 1 (speed p) with h|h
  · refine (outer_square hf hb hw p).trans (mul_le_mul_of_nonneg_right ?_ b.second_pos.le)
    exact mul_le_of_le_one_right (by positivity) (radialFactor_above hγ h)
  have hr : radialFactor γ (speed p) * speed p ^ 2 ≤ 1 := by
    rw [sq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (radialFactor_times_speed hγ.1.le h₀ h) h₀).trans
      ((one_mul _).trans_le h)
  rw [squareGainLog,← Real.norm_eq_abs,gainConstant]
  have he := norm_integral_le_of_norm_le ((b.second_integrable _).const_mul _)
    (ae_of_all _ (hf.log_square_bound hb hw p))
  rw [integral_const_mul,b.second_integral] at he
  refine he.trans ?_
  rw [mul_assoc _ (radialFactor _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hr) b.second_pos.le

end Continuation.Terminal
end FengWangKac.Boltzmann
