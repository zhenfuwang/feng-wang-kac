import FengWangKac.KacProcessPropagator

/-! # Chronological restrictions of a finite initial law -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical

structure Observation (E : Type*) [MeasurableSpace E] where
  time : ℝ
  nonneg : 0 ≤ time
  event : Set E
  measurable : MeasurableSet event

abbrev Answers (E : Type*) [MeasurableSpace E] := Observation E → Bool

def yes (I : Finset (Observation E)) : Set (Answers E) :=
  {ω | ∀ i ∈ I, ω i = true}

variable {P : Propagator ρ} {I : Finset (Observation E)} {i : Observation E}

/-- A record is a finite collection of observations that were all
affirmative. Its residual measure is the unnormalized law at time t. -/
inductive Record (P : Propagator ρ) (μ : Measure E) :
    Finset (Observation E) → ℝ → Measure E → Prop where
  | start : Record P μ ∅ 0 μ
  | move {I s ν t} (h : Record P μ I s ν) (hst : s ≤ t) :
      Record P μ I t (P.act (t-s) ν)
  | hit {I ν} (i : Observation E)
      (h : Record P μ I i.time ν) : Record P μ (insert i I) i.time (ν.restrict i.event)

namespace Record

theorem nonneg (h : Record P μ I t ν) : 0 ≤ t := by
  induction h with
  | start => exact le_rfl
  | move _ hst ih => exact ih.trans hst
  | hit i _ _ => exact i.nonneg

theorem bound (h : Record P μ I t ν) (hm : μ ≤ ρ) : ν ≤ ρ := by
  induction h with
  | start => exact hm
  | move _ hst ih => exact P.bound ih (sub_nonneg.mpr hst)
  | hit _ _ ih => exact Measure.restrict_le_self.trans ih

theorem time (h : Record P μ I t ν) (hi : i ∈ I) : i.time ≤ t := by
  induction h with
  | start => exact (Finset.notMem_empty _ hi).elim
  | move _ hst ih => exact (ih hi).trans hst
  | hit j _ ih =>
    rcases Finset.mem_insert.mp hi with rfl|hx
    · exact le_rfl
    exact ih hx

end Record

end FengWangKac.KacProcess
