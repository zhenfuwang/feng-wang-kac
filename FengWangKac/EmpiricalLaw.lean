import FengWangKac.EmpiricalBounded

/-!
# The empirical probability measure

On a nonempty configuration the empirical law puts weight 1/N
on each label, including multiplicities. At the unused index zero
it is defined to be the point mass at the origin.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology ENNReal

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ}

def PositiveDensity.law (hf : PositiveDensity f) : ProbabilityMeasure Velocity := by
  refine ⟨volume.withDensity (fun v => ENNReal.ofReal (f v)),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ fun v => (hf.pos v).le),
    hf.mass,ENNReal.ofReal_one]

theorem PositiveDensity.integral_law (hf : PositiveDensity f) (φ : Velocity → ℝ) :
    (∫ v, φ v ∂(hf.law : Measure Velocity)) = ∫ v, φ v * f v := by
  rw [PositiveDensity.law,ProbabilityMeasure.coe_mk,
    integral_withDensity_eq_integral_toReal_smul₀ hf.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with v
  rw [ENNReal.toReal_ofReal (hf.pos v).le,smul_eq_mul,mul_comm]

private theorem probability_empirical (V : Configuration N) (hn : 0 < N) :
    IsProbabilityMeasure ((N:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (V i)) := by
  constructor
  rw [Measure.smul_apply,Measure.finset_sum_apply,smul_eq_mul]
  simp only [measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

def empiricalLaw (V : Configuration N) : ProbabilityMeasure Velocity :=
  if hn : 0 < N then ⟨_,probability_empirical V hn⟩ else ⟨Measure.dirac 0,inferInstance⟩

theorem empiricalLaw_eq (hn : 0 < N) (V : Configuration N) :
    (empiricalLaw V : Measure Velocity) = (N:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (V i) := by
  rw [empiricalLaw,dif_pos hn]
  rfl

theorem integral_empiricalLaw (hn : 0 < N) (V : Configuration N) (φ : Velocity → ℝ) :
    (∫ v, φ v ∂(empiricalLaw V : Measure Velocity)) = empiricalAverage φ V := by
  rw [empiricalLaw_eq hn,integral_smul_measure,
    integral_finset_sum_measure (fun i _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    empiricalAverage,div_eq_inv_mul]

/-- Continuity holds into the weak topology on probability measures. -/
theorem continuous_empiricalLaw : Continuous (empiricalLaw (N := N)) := by
  by_cases hn : 0 < N
  · rw [continuous_iff_continuousAt]
    intro V
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    simp only [integral_empiricalLaw hn]
    exact (continuous_empiricalAverage φ.continuous).continuousAt
  · change Continuous (fun V : Configuration N => empiricalLaw V)
    simp only [empiricalLaw,dif_neg hn]
    exact continuous_const

end FengWangKac
