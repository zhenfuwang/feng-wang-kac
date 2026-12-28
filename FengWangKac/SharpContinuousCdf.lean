import Mathlib.Probability.CDF

/-! # The distribution function of an atomless source -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Sampling

variable {μ ν : Measure ℝ} {x y t u : ℝ}

theorem continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.mpr ?_
  rw [(cdf μ).rightLim_eq]
  have he := (cdf μ).measure_singleton x
  rw [measure_cdf,measure_singleton,eq_comm,ENNReal.ofReal_eq_zero,sub_nonpos] at he
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) he

theorem cdf_hits (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (ht : t ∈ Ioo (0:ℝ) 1) : ∃ x, cdf μ x = t :=
  intermediate_value_univ₂_eventually₂ (f := cdf μ) (g := fun _ => t)
    (continuous_cdf μ) continuous_const
    ((tendsto_cdf_atBot μ).eventually (ge_mem_nhds ht.1))
    ((tendsto_cdf_atTop μ).eventually (le_mem_nhds ht.2))

theorem cdf_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (ht : t ≤ 1) :
    t ≤ μ.real {x | cdf μ x < t} := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨x,hx⟩ := cdf_hits μ (t := r) ⟨measureReal_nonneg.trans_lt hr,hr'.trans_le ht⟩
  rw [← hx,cdf_eq_real] at hr
  exact hr.not_ge (measureReal_mono fun z hz => ((monotone_cdf μ) hz).trans_lt (hx.trans_lt hr'))

theorem cdf_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (ht : 0 ≤ t) :
    μ.real {x | cdf μ x ≤ t} ≤ t := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨x,hx⟩ := cdf_hits μ (t := r) ⟨ht.trans_lt hr,hr'.trans_le measureReal_le_one⟩
  rw [← hx,cdf_eq_real] at hr'
  apply hr'.not_ge
  refine measureReal_mono ?_
  intro z hz
  exact le_of_not_gt fun hxz =>
    hr.not_ge (hx.symm.trans_le (((monotone_cdf μ) hxz.le).trans hz))

end FengWangKac.Sharp.Sampling
