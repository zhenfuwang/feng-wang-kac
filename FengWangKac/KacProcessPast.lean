import FengWangKac.KacProcessSums

/-! # The natural sigma algebra of past observations -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

open MeasurableSpace
variable {Ω : Type*} {X : ℝ → Ω → E}

def cylinders (X : ℝ → Ω → E) (s : ℝ) : Set (Set Ω) :=
  {A | ∃ I, (∀ i ∈ I, i.time ≤ s) ∧ history X I = A}

def past (X : ℝ → Ω → E) (s : ℝ) : MeasurableSpace Ω := generateFrom (cylinders X s)

theorem cylinders_pi (X : ℝ → Ω → E) (s : ℝ) : IsPiSystem (cylinders X s) := by
  rintro _ ⟨I,hI,rfl⟩ _ ⟨J,hJ,rfl⟩ _
  refine ⟨I ∪ J,?_,history_union⟩
  intro i hi
  exact (Finset.mem_union.mp hi).elim (hI i) (hJ i)

theorem past_mono (X : ℝ → Ω → E) (hst : s ≤ t) : past X s ≤ past X t := by
  apply generateFrom_mono
  rintro _ ⟨I,hI,rfl⟩
  exact ⟨I,fun i hi => (hI i hi).trans hst,rfl⟩

theorem past_time (X : ℝ → Ω → E) (hs : 0 ≤ s) (hst : s ≤ t) :
    Measurable[past X t] (X s) := by
  intro A hA
  apply measurableSet_generateFrom
  let j : Observation E := ⟨s,hs,A,hA⟩
  refine ⟨{j},?_,history_singleton⟩
  intro i hi
  rw [Finset.mem_singleton.mp hi]
  exact hst

theorem past_le [MeasurableSpace Ω] (hX : ∀ t, 0 ≤ t → Measurable (X t)) (s : ℝ) :
    past X s ≤ (inferInstance : MeasurableSpace Ω) := by
  refine generateFrom_le ?_
  rintro _ ⟨I,_,rfl⟩
  exact history_measurable hX I

end FengWangKac.KacProcess
