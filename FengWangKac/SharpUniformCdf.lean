import FengWangKac.SharpContinuousCdf

/-! # The probability integral transform on the open unit interval -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Sampling

variable {μ ν : Measure ℝ} {x y t u : ℝ}

theorem cdf_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (ht : t ∈ Icc (0:ℝ) 1) : μ.real {x | cdf μ x ≤ t} = t := by
  refine le_antisymm (cdf_upper μ ht.1) ((cdf_lower μ ht.2).trans ?_)
  exact measureReal_mono fun x h => (show cdf μ x < t from h).le

theorem cdf_interior (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    ∀ᵐ x ∂μ, cdf μ x ∈ Ioo (0:ℝ) 1 := by
  have hlo : ∀ᵐ x ∂μ, 0 < cdf μ x := by
    rw [ae_iff]
    simp only [not_lt]
    exact (measureReal_eq_zero_iff).mp (cdf_uniform μ ⟨le_rfl,zero_le_one⟩)
  have hhi : ∀ᵐ x ∂μ, cdf μ x < 1 := by
    have he : μ.real {x | cdf μ x < 1} = 1 :=
      le_antisymm measureReal_le_one (cdf_lower μ le_rfl)
    rw [ae_iff]
    refine (prob_compl_eq_zero_iff (measurableSet_lt (monotone_cdf μ).measurable
      (measurable_const (a := (1:ℝ))))).mpr ?_
    rw [← ofReal_measureReal,he,ENNReal.ofReal_one]
  exact hlo.and hhi

end FengWangKac.Sharp.Sampling
