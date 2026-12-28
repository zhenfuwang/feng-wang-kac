import FengWangKac.SharpUniformCdf

/-! # Generalized inverse for a target law with possible atoms -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Sampling

variable {μ ν : Measure ℝ} {x y t u : ℝ}

def quantile (ν : Measure ℝ) (t : ℝ) :=
  if t ∈ Ioo (0:ℝ) 1 then sInf {x | t ≤ cdf ν x} else 0

theorem quantile_le (ν : Measure ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    quantile ν t ≤ x ↔ t ≤ cdf ν x := by
  let A := {z | t ≤ cdf ν z}
  have ha : A.Nonempty := ((tendsto_cdf_atTop ν).eventually (le_mem_nhds ht.2)).exists
  have hb : BddBelow A := by
    obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds ht.1)).exists
    exact ⟨a,fun z hz => le_of_not_gt fun h =>
      ha.not_ge ((show t ≤ cdf ν z from hz).trans (monotone_cdf ν h.le))⟩
  rw [quantile,if_pos ht]
  refine ⟨fun hx => ?_,fun h => csInf_le hb h⟩
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (((cdf ν).right_continuous x).mono Ioi_subset_Ici_self) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt ha (hx.trans_lt hy)
  exact le_trans hz (monotone_cdf ν hzy.le)

theorem quantile_measurable (ν : Measure ℝ) : Measurable (quantile ν) := by
  refine measurable_of_Iic fun x => ?_
  have he : quantile ν ⁻¹' Iic x =
      (Ioo (0:ℝ) 1 ∩ Iic (cdf ν x)) ∪ ((Ioo (0:ℝ) 1)ᶜ ∩ (fun _ : ℝ => (0:ℝ)) ⁻¹' Iic x) := by
    ext t
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · simp [ht,quantile_le ν ht]
    simp [ht,quantile]
  rw [he]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (measurable_const measurableSet_Iic))

end FengWangKac.Sharp.Sampling
