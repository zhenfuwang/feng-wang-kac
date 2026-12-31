import FengWangKac.BoltzmannHSLxhJoin

/-! # Smoothing the value functions by finite-dimensional convolution -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

/-- A smooth compact averaging kernel. No smoothness of the value functions
in time is required anywhere. -/
structure Localizer (m : Measure E) (r : ℝ) where
  k : E → ℝ
  sm : ContDiff ℝ 1 k
  pos : ∀ z, 0 ≤ k z
  unit : (∫ z, k z ∂m) = 1
  support : ∀ z, k z ≠ 0 → ‖z‖ ≤ r

variable (q : Localizer m r) {F G : E → ℝ}

theorem Localizer.compact : HasCompactSupport q.k := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) r)
  intro z hz
  simpa [Metric.mem_closedBall] using q.support z hz

theorem Localizer.int : Integrable q.k m :=
  q.sm.continuous.integrable_of_hasCompactSupport q.compact

def Localizer.avg (F : E → ℝ) := convolution F q.k (ContinuousLinearMap.mul ℝ ℝ) m

theorem Localizer.formula (F : E → ℝ) (y : E) :
    q.avg F y = ∫ z, F (y-z) * q.k z ∂m := convolution_mul_swap

theorem Localizer.int_mul (hF : Continuous F) (y : E) :
    Integrable (fun z => F (y-z) * q.k z) m :=
  ((hF.comp (continuous_const.sub continuous_id)).mul q.sm.continuous).integrable_of_hasCompactSupport
    q.compact.mul_left

theorem Localizer.avg_sm (hF : Continuous F) : ContDiff ℝ 1 (q.avg F) :=
  q.compact.contDiff_convolution_right (n := 1) _ hF.locallyIntegrable q.sm

theorem Localizer.derivative (hF : Continuous F) (y v : E) :
    fderiv ℝ (q.avg F) y v = ∫ z, F z * (fderiv ℝ q.k (y-z)) v ∂m := by
  have hd := q.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hF.locallyIntegrable (μ := m)) q.sm y
  unfold Localizer.avg
  rw [hd.fderiv,convolution_precompR_apply _ hF.locallyIntegrable (q.compact.fderiv ℝ)
    (q.sm.continuous_fderiv le_rfl),convolution_mul]

theorem Localizer.compare (hF : Continuous F) (hG : Continuous G) (y w : E)
    (h : ∀ z, ‖z‖ ≤ r → F (y-z) ≤ G (w-z) + K) :
    q.avg F y ≤ q.avg G w + K := by
  rw [q.formula,q.formula]
  have hc : K = ∫ z, K*q.k z ∂m := by rw [integral_const_mul,q.unit,mul_one]
  rw [hc,← integral_add (q.int_mul hG w) (q.int.const_mul K)]
  refine integral_mono (q.int_mul hF y) ((q.int_mul hG w).add (q.int.const_mul K)) fun z => ?_
  by_cases hz : q.k z = 0
  · simp [hz]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h z (q.support z hz)) (q.pos z)

end Transport
end FengWangKac.Boltzmann
