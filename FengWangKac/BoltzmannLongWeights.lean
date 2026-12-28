import FengWangKac.BoltzmannLongMarginal
import FengWangKac.SharpDualPolynomial
import FengWangKac.RelaxationTail

/-! # Logarithmic moments of Gaussian reference laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem common (hf : PositiveDensity f) (hb : TwoGaussians f c C a A) :
    GaussianProfile (min c a) (max C A) f :=
  hb.profile hf (min_le_left _ _) (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)

theorem moment_int (hf : PositiveDensity f) (hb : TwoGaussians f c C a A)
    (hn : 0 < n) : Integrable (fun v => bracket v^n * f v) :=
  (velocityLaw_integrable hf).mp (DualFlux.bracket_power
    (lt_min hb.lower_pos hb.decay) (lt_max_of_lt_left hb.upper_pos) (common hf hb) hn).1

theorem log_int (hf : PositiveDensity f) (hb : TwoGaussians f c C a A)
    (hg : PositiveDensity g) (hu : TwoGaussians g d M l D) (hn : 0 < n) :
    Integrable (fun v => (log (g v))^n * f v) := by
  let K := logProfileBound (min d l) (max M D)
  have hp := (common hg hu).abs_log_le (lt_min hu.lower_pos hu.decay)
    (lt_max_of_lt_left hu.upper_pos)
  refine ((moment_int hf hb (mul_pos two_pos hn)).const_mul (K^n)).mono'
    ((hg.integrable.aemeasurable.log.pow_const _).mul hf.integrable.aemeasurable
      ).aestronglyMeasurable ?_
  filter_upwards [hp] with v hv
  rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (hf.pos v).le,← mul_assoc,pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf.pos v).le
  rw [← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hv _

theorem log_cross (hf : PositiveDensity f) (hb : TwoGaussians f c C a A)
    (hg : PositiveDensity g) (hu : TwoGaussians g d M l D) :
    Integrable (fun v => log (g v) * f v) := by
  simpa only [pow_one] using log_int hf hb hg hu (show 0 < 1 by decide)

theorem entropy_int (hf : PositiveDensity f) (hb : TwoGaussians f c C a A)
    (hg : PositiveDensity g) (hu : TwoGaussians g d M l D) :
    Integrable (fun v => f v * log (f v / g v)) := by
  apply ((log_cross hf hb hf hb).sub (log_cross hf hb hg hu)).congr
  filter_upwards with v
  rw [Pi.sub_apply,log_div (hf.pos v).ne' (hg.pos v).ne']
  ring

end LongTime

end FengWangKac.Boltzmann
