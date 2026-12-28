import FengWangKac.KacProcessRecordTime

/-! # Removing a terminal observation with arbitrary ties in time -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

namespace Record

theorem erase (h : Record P μ I t ν) (hm : μ ≤ ρ) (hi : i ∈ I) (ht : i.time = t) :
    ∃ η, Record P μ (I.erase i) t η ∧ ν = η.restrict i.event := by
  induction h with
  | start => exact (Finset.notMem_empty _ hi).elim
  | @move I s ν t h hst ih =>
    have he := hst.antisymm (ht ▸ h.time hi)
    subst s
    rw [sub_self,P.start (h.bound hm)]
    exact ih hi ht
  | @hit I ν j h ih =>
    by_cases he : i = j
    · subst j
      by_cases hj : i ∈ I
      · obtain ⟨η,hη,hν⟩ := ih hj rfl
        rw [Finset.insert_eq_of_mem hj,hν,Measure.restrict_restrict_of_subset (Subset.rfl)]
        exact ⟨η,hη,rfl⟩
      rw [Finset.erase_insert hj]
      exact ⟨ν,h,rfl⟩
    · obtain ⟨η,hη,hν⟩ := ih ((Finset.mem_insert.mp hi).resolve_left he) ht
      rw [Finset.erase_insert_of_ne (Ne.symm he)]
      refine ⟨_,.hit j hη,?_⟩
      rw [hν,Measure.restrict_restrict j.measurable,Measure.restrict_restrict i.measurable,
        inter_comm]

end Record

end FengWangKac.KacProcess
