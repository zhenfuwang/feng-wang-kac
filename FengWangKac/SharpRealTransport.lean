import FengWangKac.SharpInverseCdf

/-! # Sampling an arbitrary real law from an atomless probability law -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Sampling

variable {μ ν : Measure ℝ} {x y t u : ℝ}

theorem real_transport (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    [IsProbabilityMeasure ν] : MeasurePreserving (quantile ν ∘ cdf μ) μ ν := by
  have hm := (quantile_measurable ν).comp (monotone_cdf μ).measurable
  refine ⟨hm,?_⟩
  letI := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  refine Measure.eq_of_cdf _ _ ?_
  ext y
  have he : (quantile ν ∘ cdf μ) ⁻¹' Iic y =ᵐ[μ] {x | cdf μ x ≤ cdf ν y} := by
    filter_upwards [cdf_interior μ] with x hx
    exact propext (quantile_le ν hx)
  rw [cdf_eq_real,measureReal_def,Measure.map_apply hm measurableSet_Iic,measure_congr he]
  exact cdf_uniform μ ⟨cdf_nonneg ν y,cdf_le_one ν y⟩

end FengWangKac.Sharp.Sampling
