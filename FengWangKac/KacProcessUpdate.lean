import FengWangKac.KacProcessTable

/-! # Updating the answer to a binary observation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

namespace Table

def write (i : Observation E) (b : Bool) (ω : Answers E) : Answers E :=
  Function.update ω i b

theorem preimage_yes (hi : i ∉ I) (b : Bool) :
    write i b ⁻¹' yes I = yes I := by
  have he (ω : Answers E) (j) (hj : j ∈ I) : write i b ω j = ω j :=
    Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
  ext ω
  exact forall_congr' fun j => forall_congr' fun hj => by rw [he ω j hj]

theorem preimage_true : write i true ⁻¹' yes I = yes (I.erase i) := by
  ext ω
  constructor
  · intro h j hj
    have he := Finset.mem_erase.mp hj
    exact (Function.update_of_ne he.1 _ _).symm.trans (h j he.2)
  · intro h j hj
    by_cases he : j = i
    · subst j
      exact Function.update_self _ _ _
    exact (Function.update_of_ne he _ _).trans (h j (Finset.mem_erase.mpr ⟨he,hj⟩))

theorem preimage_false (hi : i ∈ I) : write i false ⁻¹' yes I = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ω h
  have hf : write i false ω i = true := h i hi
  simp [write] at hf

def mark (M : Table ρ) (i : Observation E) : Table ρ where
  get A := (M.get (write i true ⁻¹' A)).restrict i.event +
    (M.get (write i false ⁻¹' A)).restrict i.eventᶜ
  empty := by simp [M.empty]
  union A B hd := by
    rw [preimage_union,preimage_union,M.union _ _ (hd.preimage _),
      M.union _ _ (hd.preimage _),Measure.restrict_add,Measure.restrict_add]
    ac_rfl
  bound A := by
    exact (add_le_add (Measure.restrict_mono_measure (M.bound _) _)
      (Measure.restrict_mono_measure (M.bound _) _)).trans_eq
        (Measure.restrict_add_restrict_compl i.measurable)

end Table

end FengWangKac.KacProcess
