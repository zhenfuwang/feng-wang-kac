import FengWangKac.KacProcessFit
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Simultaneous limits of the finite answer tables -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

abbrev Stage (E : Type*) [MeasurableSpace E] := Finset (Observation E) × ℝ

/-- The extra time parameter lets a finite table be queried long after
its last observation. -/
theorem finite_answers (P : Propagator ρ) (hm : μ ≤ ρ) (d : Stage E) :
    ∃ M : Table ρ, ∀ ⦃I t ν⦄, (I,t) ≤ d → Record P μ I t ν → M.get (yes I) univ = ν univ := by
  let T := max d.2 (∑ i ∈ d.1, i.time)
  have hs : 0 ≤ ∑ i ∈ d.1, i.time := Finset.sum_nonneg fun i _ => i.nonneg
  have ht (i) (hi : i ∈ d.1) : i.time ≤ T :=
    (Finset.single_le_sum (f := Observation.time) (fun j _ => j.nonneg) hi).trans
      (le_max_right _ _)
  obtain ⟨M,hM⟩ := Table.fits P hm d.1 (hs.trans (le_max_right _ _)) ht
  refine ⟨M,?_⟩
  intro I t ν hd hν
  have h : t ≤ T := hd.2.trans (le_max_left _ _)
  rw [hM hd.1 (hν.move h)]
  exact P.mass (hν.bound hm) (sub_nonneg.mpr h)

theorem answer_content (P : Propagator ρ) (hm : μ ≤ ρ) :
    ∃ p : Set (Answers E) → ℝ≥0∞, p ∅ = 0 ∧
      (∀ A B, Disjoint A B → p (A ∪ B) = p A + p B) ∧
      (∀ ⦃I t ν⦄, Record P μ I t ν → p (yes I) = ν univ) := by
  choose M hM using finite_answers P hm
  let U := Ultrafilter.of (atTop : Filter (Stage E))
  let v := fun A (d : Stage E) => (M d).get A univ
  let p := fun A => (U.map (v A)).lim
  have hp (A) : Tendsto (v A) U (𝓝 (p A)) := (U.map (v A)).le_nhds_lim
  refine ⟨p,?_,?_,?_⟩
  · refine tendsto_nhds_unique (hp ∅) (tendsto_const_nhds.congr' ?_)
    filter_upwards with d
    simp [v,Table.empty]
  · intro A B hd
    refine tendsto_nhds_unique (hp (A ∪ B)) (((hp A).add (hp B)).congr' ?_)
    filter_upwards with d
    simp [v,(M d).union A B hd]
  · intro I t ν hν
    refine tendsto_nhds_unique (hp (yes I)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [show ∀ᶠ d : Stage E in U, (I,t) ≤ d from
      (eventually_ge_atTop (I,t)).filter_mono (Ultrafilter.of_le _)] with d hd using (hM d hd hν).symm

end FengWangKac.KacProcess
