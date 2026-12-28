import FengWangKac.KacProcessUpdate

/-! # Simultaneous realization of every subrecord in a finite collection -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

namespace Table

theorem Fits.mark {M : Table ρ} (h : M.Fits P μ S i.time) (hm : μ ≤ ρ) :
    (M.mark i).Fits P μ (insert i S) i.time := by
  intro I ν hI hν
  simp only [Table.mark]
  by_cases hi : i ∈ I
  · obtain ⟨η,hη,rfl⟩ := hν.erase hm hi rfl
    have hs : I.erase i ⊆ S := by
      intro j hj
      exact (Finset.mem_insert.mp (hI (Finset.mem_of_mem_erase hj))).resolve_left
        (Finset.mem_erase.mp hj).1
    rw [preimage_true,preimage_false hi,M.empty,Measure.restrict_zero,add_zero,h hs hη]
  · have hs : I ⊆ S := by
      intro j hj
      exact (Finset.mem_insert.mp (hI hj)).resolve_left (fun he => hi (he ▸ hj))
    rw [preimage_yes hi,preimage_yes hi,h hs hν,Measure.restrict_add_restrict_compl i.measurable]

theorem fits (P : Propagator ρ) (hm : μ ≤ ρ) (S : Finset (Observation E))
    (ht : 0 ≤ t) (hi : ∀ i ∈ S, i.time ≤ t) : ∃ M : Table ρ, M.Fits P μ S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · refine ⟨seed (P.bound hm ht),?_⟩
      intro I ν hI hν
      obtain rfl := Finset.subset_empty.mp hI
      rw [hν.nil hm]
      simp [seed,yes]
    obtain ⟨i,his,hmax⟩ := S.exists_max_image Observation.time hs
    have he := Finset.erase_ssubset his
    obtain ⟨M,hM⟩ := ih _ he i.nonneg (fun j hj => hmax j (Finset.mem_of_mem_erase hj))
    have hx := hM.mark hm
    rw [Finset.insert_erase his] at hx
    exact ⟨_,hx.advance hm i.nonneg (hi i his) hmax⟩

end Table

end FengWangKac.KacProcess
