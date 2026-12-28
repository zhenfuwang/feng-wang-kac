import FengWangKac.BoltzmannLongCovariance

/-! # From the energy-weighted time average to the ordinary time average -/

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

def weightedDistance (f g : Velocity → ℝ) : ℝ :=
  ∫ v, |linearEnergy v * f v - linearEnergy v * g v|

def WeightedAverage (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) :=
  Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, weightedDistance (u t) g) / T) atTop (𝓝 0)

theorem weighted_formula (f g : Velocity → ℝ) :
    weightedDistance f g = ∫ v, (1+‖v‖^2) * |f v-g v| := by
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [← mul_sub,abs_mul,abs_of_pos (linearEnergy_pos v)]
  rfl

theorem stationary_energy (hg : Stationary g d M l D) :
    Integrable (fun v => linearEnergy v * g v) := by
  simpa only [linearEnergy,add_mul,one_mul] using
    (show Integrable (fun v => g v + ‖v‖^2*g v) from
      hg.density.integrable.add (energy_int hg.density hg.bounds))

theorem distance_le_weighted (hf : LogSlice f c C a A L) (hg : Stationary g d M l D) :
    velocityL1 f g ≤ weightedDistance f g := by
  refine integral_mono (hf.density.integrable.sub hg.density.integrable).abs
    ((energy_density hf).sub (stationary_energy hg)).abs (fun v => ?_)
  simp only [← mul_sub,abs_mul,abs_of_pos (linearEnergy_pos v)]
  exact le_mul_of_one_le_left (abs_nonneg _) (linearEnergy_one v)

theorem continuous_weighted (h : Regular b γ u) (hg : Stationary g d M l D) (ht : 0 ≤ T) :
    ContinuousOn (fun t => weightedDistance (u t) g) (Icc 0 T) := by
  obtain ⟨c,C,a,A,L,hu⟩ := h T ht
  refine continuousOn_of_dominated (F := fun t v =>
    |linearEnergy v * u t v - linearEnergy v * g v|) ?_ ?_
    ((energy_bell hu.initial.bounds.decay C).add (stationary_energy hg)) ?_
  · exact fun t ht' => ((energy_density (hu.slice t ht')).sub
      (stationary_energy hg)).abs.aestronglyMeasurable
  · intro t ht'
    filter_upwards with v
    simp only [Real.norm_eq_abs,abs_abs,Pi.add_apply,← mul_sub,← mul_add,abs_mul,
      abs_of_pos (linearEnergy_pos v)]
    have hp := hu.slice t ht'
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      ((abs_of_pos (hp.density.pos v)).trans_le (hp.bounds.upper v))
      (abs_of_pos (hg.density.pos v)).le)) (linearEnergy_pos v).le
  exact ae_of_all _ fun v =>
    ((continuousOn_const.mul (hu.continuous_time v)).sub continuousOn_const).abs

theorem WeightedAverage.averaged (ha : WeightedAverage u g)
    (hu : Regular b γ u) (hg : Stationary g d M l D) : Averaged u g := by
  refine squeeze_zero' ?_ ?_ ha
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
    exact div_nonneg (intervalIntegral.integral_nonneg ht fun t _ => velocityL1_nonneg _ _) ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on ht
    ((continuous_distance hu hg.density ht).intervalIntegrable_of_Icc ht)
    ((continuous_weighted hu hg ht).intervalIntegrable_of_Icc ht) (fun t h => ?_)) ht
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice h.1
  exact distance_le_weighted hf hg

end LongTime

end FengWangKac.Boltzmann
