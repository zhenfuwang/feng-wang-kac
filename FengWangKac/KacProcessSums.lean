import FengWangKac.KacProcessRealization
import Mathlib.MeasureTheory.Measure.Sub

/-! # Normality of a finite mass preserving propagator -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

namespace Propagator
variable (P : Propagator ρ) [IsFiniteMeasure ρ]

theorem mono (h : μ ≤ ν) (hb : ν ≤ ρ) (ht : 0 ≤ t) : P.act t μ ≤ P.act t ν := by
  letI := isFiniteMeasure_of_le _ (h.trans hb)
  have he := Measure.sub_add_cancel_of_le h
  have hx := P.add (show ν - μ + μ ≤ ρ by rwa [he]) ht
  rw [he] at hx
  rw [hx]
  exact Measure.le_add_left le_rfl

omit [IsFiniteMeasure ρ] in
theorem finite_sum {ι : Type*} (m : ι → Measure E) (S : Finset ι)
    (hb : (∑ i ∈ S, m i) ≤ ρ) (ht : 0 ≤ t) :
    P.act t (∑ i ∈ S, m i) = ∑ i ∈ S, P.act t (m i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using P.vanish ht
  | insert i S hi ih =>
    rw [Finset.sum_insert hi] at hb
    rw [Finset.sum_insert hi,Finset.sum_insert hi,P.add hb ht,ih (Measure.le_add_left le_rfl |>.trans hb)]

theorem sum {m : ℕ → Measure E} (hb : Measure.sum m ≤ ρ) (ht : 0 ≤ t) :
    P.act t (Measure.sum m) = Measure.sum (fun i => P.act t (m i)) := by
  have h (S : Finset ℕ) : (∑ i ∈ S, m i) ≤ Measure.sum m := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.finset_sum_apply,Measure.sum_apply _ hA]
    exact ENNReal.sum_le_tsum _
  have hle : Measure.sum (fun i => P.act t (m i)) ≤ P.act t (Measure.sum m) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.sum_apply _ hA]
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    have hu := P.mono (h S) hb ht A
    rwa [P.finite_sum m S ((h S).trans hb) ht,Measure.finset_sum_apply] at hu
  letI := isFiniteMeasure_of_le _ (hle.trans (P.bound hb ht))
  refine (Measure.eq_of_le_of_measure_univ_eq hle ?_).symm
  rw [P.mass hb ht,Measure.sum_apply _ MeasurableSet.univ,Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun i => P.mass ((Measure.le_sum m i).trans hb) ht

end Propagator

end FengWangKac.KacProcess
