import FengWangKac.EmpiricalLaw
import FengWangKac.EmpiricalChaos
import FengWangKac.MarginalSequence

/-!
# Empirical convergence in the space of probability measures

The empirical measures converge in probability to a fixed law if the
probability outside every neighborhood of that law tends to zero.
Neighborhoods are taken in the weak topology. We use outer probability
so the definition applies also to neighborhoods that are not open.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction

namespace FengWangKac

variable {F : ∀ n, Configuration n → ℝ} {f : Velocity → ℝ} {N : ℕ}

/-- The neighborhood formulation of Section 1.2. -/
def EmpiricalLawConvergence (F : ∀ n, Configuration n → ℝ) {f : Velocity → ℝ}
    (hf : PositiveDensity f) : Prop :=
  ∀ U ∈ 𝓝 hf.law,
    Tendsto (fun n => (ParticleFisher.law (F n)).real {V | empiricalLaw V ∉ U}) atTop (𝓝 0)

namespace Empirical

/-- Sets of asymptotically full probability form a filter. Closure under
finite intersection is the union bound for finitely many failed tests. -/
def highProbability (hF : ProbabilityFamily F) : Filter (ProbabilityMeasure Velocity) where
  sets := {U | Tendsto (fun n => (ParticleFisher.law (F n)).real
    {V | empiricalLaw V ∉ U}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro U W h hsub
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hi := Integrable.of_integral_ne_zero ((hF n hn).2.trans_ne one_ne_zero)
    letI := ParticleFisher.finite_law hi
    exact measureReal_mono fun V hv hu => hv (hsub hu)
  inter_sets := by
    intro U W h₁ h₂
    change Tendsto (fun n => (ParticleFisher.law (F n)).real
      {V | empiricalLaw V ∉ U}) atTop (𝓝 0) at h₁
    change Tendsto (fun n => (ParticleFisher.law (F n)).real
      {V | empiricalLaw V ∉ W}) atTop (𝓝 0) at h₂
    have ht := h₁.add h₂
    rw [zero_add] at ht
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) ht
    rw [show {V : Configuration n | empiricalLaw V ∉ U ∩ W} =
      {V | empiricalLaw V ∉ U} ∪ {V | empiricalLaw V ∉ W} by
      ext V
      simp only [mem_setOf_eq,mem_union,mem_inter_iff,not_and_or]]
    exact measureReal_union_le _ _

theorem law_event {D : Configuration N → ℝ} (hn : 0 ≤ᵐ[volume] D)
    (hm : (∫ V, D V) = 1) (s : Set (Configuration N)) :
    (ParticleFisher.law D).real s = ∫ V in s, D V := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have h : ∀ᵐ V ∂volume.restrict s, 0 ≤ D V := ae_restrict_of_ae hn
  rw [measureReal_def,ParticleFisher.law,withDensity_apply',
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn h,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h)]

private theorem observation (hF : ProbabilityFamily F) (hf : PositiveDensity f)
    (φ : Velocity →ᵇ ℝ) (ε : ℝ) :
    (∀ᶠ μ : ProbabilityMeasure Velocity in highProbability hF, dist (∫ v, φ v ∂(μ : Measure Velocity))
      (∫ v, φ v ∂(hf.law : Measure Velocity)) < ε) ↔
    Tendsto (fun n => ∫ V in {V : Configuration n |
      ε ≤ |empiricalAverage φ V - ∫ v, φ v * f v|}, F n V) atTop (𝓝 0) := by
  change Tendsto (fun n => (ParticleFisher.law (F n)).real
    {V | ¬ dist (∫ v, φ v ∂(empiricalLaw V : Measure Velocity))
      (∫ v, φ v ∂(hf.law : Measure Velocity)) < ε}) atTop (𝓝 0) ↔ _
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [law_event (hF n hn).1 (hF n hn).2]
  simp only [Real.dist_eq,integral_empiricalLaw hn,hf.integral_law,not_lt]

end Empirical

/-- Equivalence of the neighborhood and test formulations. Mathlib's
weak convergence criterion is applied to the high-probability filter
on laws. This step needs no exchangeability. -/
theorem empiricalLaw_iff (hF : ProbabilityFamily F) (hf : PositiveDensity f) :
    EmpiricalLawConvergence F hf ↔ EmpiricalConvergence F f := by
  have hh : EmpiricalLawConvergence F hf ↔ Tendsto id (Empirical.highProbability hF)
      (𝓝 hf.law) := Iff.rfl
  rw [hh,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto,
    empirical_iff_boundedContinuous]
  refine forall_congr' fun φ => ?_
  rw [Metric.tendsto_nhds]
  exact forall_congr' fun ε => forall_congr' fun _ => Empirical.observation hF hf φ ε

/-- Exchangeable chaos is equivalent to convergence in probability of
the empirical measures in the weak topology of probability measures. -/
theorem tensorChaos_iff_empiricalLaw (hF : ProbabilityFamily F) (hf : PositiveDensity f)
    (hx : ∀ n, 0 < n → ExchangeableDensity (F n)) :
    TensorChaos F f ↔ EmpiricalLawConvergence F hf := by
  rw [empiricalLaw_iff hF hf]
  exact tensorChaos_iff_empirical hf fun n hn => ⟨(hF n hn).1,(hF n hn).2,hx n hn⟩

end FengWangKac
