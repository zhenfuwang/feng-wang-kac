import FengWangKac.KacProcessRecord

/-! # Factoring a record at a time after its last observation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

namespace Record

theorem empty (P : Propagator ρ) (μ : Measure E) (ht : 0 ≤ t) :
    Record P μ ∅ t (P.act t μ) := by
  simpa only [sub_zero] using (Record.start (P := P) (μ := μ)).move ht

theorem factor (h : Record P μ I t ν) (hm : μ ≤ ρ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hi : ∀ i ∈ I, i.time ≤ s) :
    ∃ η, Record P μ I s η ∧ ν = P.act (t-s) η := by
  induction h with
  | start =>
    have hx := hs.antisymm hst
    subst s
    exact ⟨μ,.start,by rw [sub_self,P.start hm]⟩
  | @move I r ν t h hrt ih =>
    rcases le_total r s with hrs | hsr
    · refine ⟨_,h.move hrs,?_⟩
      rw [P.compose (h.bound hm) (sub_nonneg.mpr hrs) (sub_nonneg.mpr hst)]
      congr 1
      abel
    · obtain ⟨η,hη,rfl⟩ := ih hsr hi
      refine ⟨η,hη,?_⟩
      rw [P.compose (hη.bound hm) (sub_nonneg.mpr hsr) (sub_nonneg.mpr hrt)]
      congr 1
      abel
  | hit i h _ =>
    have hx := hst.antisymm (hi i (Finset.mem_insert_self ..))
    subst s
    exact ⟨_,.hit i h,by rw [sub_self,P.start ((h.hit i).bound hm)]⟩

theorem nil (h : Record P μ ∅ t ν) (hm : μ ≤ ρ) : ν = P.act t μ := by
  generalize he : (∅ : Finset (Observation E)) = I at h
  induction h with
  | start => exact (P.start hm).symm
  | move h hst ih =>
    rw [ih he,P.compose hm h.nonneg (sub_nonneg.mpr hst),add_sub_cancel]
  | hit i _ _ => exact (Finset.notMem_empty i (he.symm ▸ Finset.mem_insert_self ..)).elim

end Record

end FengWangKac.KacProcess
