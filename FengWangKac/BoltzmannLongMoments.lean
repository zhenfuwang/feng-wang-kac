import FengWangKac.BoltzmannLongWeights
import FengWangKac.BoltzmannThermal
import FengWangKac.BoltzmannLocalMoments

/-! # Cancellation of the logarithm of the shifted Maxwellian by the collision invariants -/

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

theorem thermal_stationary (ht : 0 < τ) (w : Velocity) :
    ∃ d M l D, Stationary (thermal τ w) d M l D :=
  ⟨_,_,_,_,thermal_density ht w,(continuous_thermal τ w).measurable,
    shifted_bounds (thermalScale_pos ht) (by positivity : 0 < 1/(2*τ)) w,
    thermal_equilibrium τ w⟩

theorem energy_int (hf : PositiveDensity f) (hb : TwoGaussians f c C a A) :
    Integrable (fun v => ‖v‖^2 * f v) := by
  refine (moment_int hf hb (show 0 < 2 by decide)).mono'
    ((measurable_id.norm.pow_const 2).aemeasurable.mul hf.integrable.aemeasurable
      ).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.pos _).le),bracket_sq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hf.pos _).le

theorem momentum_int (hf : PositiveDensity f) (hb : TwoGaussians f c C a A)
    (w : Velocity) : Integrable (fun v => ⟪v,w⟫_ℝ * f v) := by
  have hm : Continuous (fun v : Velocity => ⟪v,w⟫_ℝ) := by fun_prop
  refine ((moment_int hf hb (show 0 < 2 by decide)).const_mul ‖w‖).mono'
    (hm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hf.pos _).le,bracket_sq,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm v w).trans ?_) (hf.pos _).le
  rw [mul_comm ‖w‖]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖v‖-1)]) (norm_nonneg _)

theorem log_thermal_mean (ht : 0 < τ) (w : Velocity) (hf : PositiveDensity f)
    (hb : TwoGaussians f c C a A) :
    (∫ v, log (thermal τ w v) * f v) =
      (log (thermalScale τ) - ‖w‖^2 / (2*τ)) * (∫ v, f v) -
      (1/(2*τ)) * (∫ v, ‖v‖^2 * f v) + (1/τ) * (∫ v, ⟪v,w⟫_ℝ * f v) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub' (hf.integrable.const_mul _) ((energy_int hf hb).const_mul _),
    ← integral_add ((hf.integrable.const_mul _).sub ((energy_int hf hb).const_mul _))
      ((momentum_int hf hb w).const_mul _)]
  apply integral_congr_ae
  filter_upwards with v
  rw [Pi.sub_apply,thermal,bell,log_mul (thermalScale_pos ht).ne' (exp_pos _).ne',
    log_exp,norm_sub_sq_real]
  ring

theorem log_balance (ht : 0 < τ) (hf : PositiveDensity f) (hb : TwoGaussians f c C a A)
    (hs : SameMoments f (thermal τ w)) :
    (∫ v, log (thermal τ w v) * f v) =
      ∫ v, log (thermal τ w v) * thermal τ w v := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary ht w
  rw [log_thermal_mean ht w hf hb,log_thermal_mean ht w hg.density hg.bounds,
    hs.mass,hs.energy,hs.momentum]

end LongTime

end FengWangKac.Boltzmann
