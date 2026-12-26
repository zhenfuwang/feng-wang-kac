import FengWangKac.EnergyTail
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Energy laws determined by smooth tests

Section 3.1 requires conservation for unbounded observables, such as the
exponential moment of the total energy. Equality on smooth compactly
supported tests suffices. We prove this by approximating half-lines,
identifying the pushforward measures, then transferring integrability.
-/

noncomputable section

open MeasureTheory Set Filter Real
open scoped ContDiff Topology

namespace FengWangKac

/- At a fixed point the approximation eventually equals the indicator,
including at the right endpoint. This works for measures with atoms. -/
private def smoothIic (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  smoothTransition (n + x) * smoothTransition (1 + (n + 1) * (a - x))

private theorem smoothIic_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (smoothIic a n) := by
  unfold smoothIic
  fun_prop

private theorem smoothIic_compact (a : ℝ) (n : ℕ) : HasCompactSupport (smoothIic a n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(n : ℝ)) (b := a + 1)) ?_
  intro x hx
  change smoothIic a n x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    rw [smoothIic, smoothTransition.zero_of_nonpos (by linarith : (n : ℝ) + x ≤ 0), zero_mul]
  · by_contra! h
    have hle : 1 + ((n : ℝ) + 1) * (a - x) ≤ 0 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    apply hx
    rw [smoothIic, smoothTransition.zero_of_nonpos hle, mul_zero]

private theorem smoothIic_limit (a x : ℝ) :
    Tendsto (fun n => smoothIic a n x) atTop (𝓝 ((Iic a).indicator (1 : ℝ → ℝ) x)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : x ≤ a
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 - x))]
      with n hn
    have h₁ : 1 ≤ (n : ℝ) + x := by linarith
    have h₂ : 1 ≤ 1 + ((n : ℝ) + 1) * (a - x) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h))
    rw [indicator_of_mem (mem_Iic.mpr h), smoothIic,
      smoothTransition.one_of_one_le h₁, smoothTransition.one_of_one_le h₂, one_mul]
    rfl
  · have hp : 0 < x - a := sub_pos.mpr (lt_of_not_ge h)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / (x - a)))] with n hn
    have hle : 1 + ((n : ℝ) + 1) * (a - x) ≤ 0 := by
      linarith only [(div_le_iff₀ hp).mp hn, hp]
    rw [indicator_of_notMem (show x ∉ Iic a from h), smoothIic,
      smoothTransition.zero_of_nonpos hle, mul_zero]

private theorem integral_smoothIic_limit (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun n => ∫ x, smoothIic a n x ∂μ) atTop (𝓝 (μ.real (Iic a))) := by
  rw [← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (smoothIic_smooth a n).continuous.aestronglyMeasurable)
    (integrable_const _) ?_ (ae_of_all _ (smoothIic_limit a))
  intro n
  filter_upwards with x
  unfold smoothIic
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_right (smoothTransition.nonneg _)
    (smoothTransition.le_one _)).trans (smoothTransition.le_one _)

/-- A uniqueness principle on the real line for finite measures. -/
theorem measure_eq_of_smooth_tests {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ = ν := by
  apply Measure.ext_of_Iic
  intro a
  have heq (n : ℕ) := h _ (smoothIic_smooth a n) (smoothIic_compact a n)
  have ht := integral_smoothIic_limit μ a
  simp_rw [heq] at ht
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    (tendsto_nhds_unique ht (integral_smoothIic_limit ν a))

variable {N : ℕ} {F F₀ : Configuration N → ℝ} {φ : ℝ → ℝ}

/-- Distribution of the total energy under a nonnegative density. -/
def energyLaw (F : Configuration N → ℝ) : Measure ℝ :=
  (volume.withDensity (fun V => ENNReal.ofReal (F V))).map energy

theorem energyLaw_finite (hi : Integrable F) : IsFiniteMeasure (energyLaw F) := by
  letI := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  unfold energyLaw
  infer_instance

theorem integral_energyLaw (hi : Integrable F) (hF : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hφ : Measurable φ) :
    (∫ x, φ x ∂energyLaw F) = ∫ V, φ (energy V) * F V := by
  unfold energyLaw
  rw [integral_map continuous_energy.measurable.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hF] with V hv
  rw [ENNReal.toReal_ofReal hv, smul_eq_mul, mul_comm]

theorem integrable_energyLaw_iff (hi : Integrable F) (hF : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hφ : Measurable φ) :
    Integrable φ (energyLaw F) ↔ Integrable (fun V => φ (energy V) * F V) := by
  unfold energyLaw
  rw [integrable_map_measure hφ.aestronglyMeasurable continuous_energy.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hF] with V hv
  rw [ENNReal.toReal_ofReal hv, smul_eq_mul, mul_comm]
  rfl

/-- Smooth compactly supported observables determine every integrable
measurable observable of the total energy, with no boundedness restriction. -/
theorem preservesEnergyLaw_of_smooth_tests
    (hi₀ : Integrable F₀) (h₀ : ∀ᵐ V ∂volume, 0 ≤ F₀ V)
    (hi : Integrable F) (hF : ∀ᵐ V ∂volume, 0 ≤ F V)
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ V, φ (energy V) * F V) = ∫ V, φ (energy V) * F₀ V) :
    PreservesEnergyLaw F₀ F := by
  letI := energyLaw_finite hi₀
  letI := energyLaw_finite hi
  have heq : energyLaw F = energyLaw F₀ := by
    apply measure_eq_of_smooth_tests
    intro φ hφ hc
    rw [integral_energyLaw hi hF hφ.continuous.measurable,
      integral_energyLaw hi₀ h₀ hφ.continuous.measurable]
    exact htest φ hφ hc
  intro φ hφ hint
  constructor
  · rw [← integrable_energyLaw_iff hi hF hφ, heq, integrable_energyLaw_iff hi₀ h₀ hφ]
    exact hint
  · rw [← integral_energyLaw hi hF hφ, heq, integral_energyLaw hi₀ h₀ hφ]

end FengWangKac
