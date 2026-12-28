import FengWangKac.KacProcessAnswerContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Clopen

/-! # From finite additivity to a measure on all answer coordinates -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

variable {ι : Type*}

/-- A compact algebra generating the product sigma algebra, even when
the collection of questions is uncountable. -/
def squares (ι : Type*) : Set (Set (ι → Bool)) :=
  {A | IsClopen A ∧ MeasurableSet A}

theorem squares_ring : IsSetRing (squares ι) where
  empty_mem := ⟨isClopen_empty,MeasurableSet.empty⟩
  union_mem _ _ h k := ⟨h.1.union k.1,h.2.union k.2⟩
  diff_mem _ _ h k := ⟨h.1.diff k.1,h.2.diff k.2⟩

theorem squares_generate :
    (inferInstance : MeasurableSpace (ι → Bool)) = MeasurableSpace.generateFrom (squares ι) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h => h.2)
  refine iSup_le fun i => ?_
  rw [← measurable_iff_comap_le]
  intro A hA
  exact MeasurableSpace.measurableSet_generateFrom
    (show (fun ω : ι → Bool => ω i) ⁻¹' A ∈ squares ι from
      ⟨(isClopen_discrete _).preimage (continuous_apply _),measurable_pi_apply i hA⟩)

theorem squares_sigma (m : AddContent (squares ι)) : m.IsSigmaSubadditive := by
  intro f hf hu
  have hc := hu.1.isClosed.isCompact
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover f (fun n => (hf n).1.isOpen) (Subset.refl _)
  have he : (⋃ n, f n) = ⋃ n ∈ S, f n :=
    Subset.antisymm hS (iUnion₂_subset fun n _ => subset_iUnion f n)
  rw [he]
  exact (addContent_biUnion_le squares_ring (fun n _ => hf n)).trans
    (ENNReal.sum_le_tsum _)

theorem measure_of_answers (p : Set (ι → Bool) → ℝ≥0∞) (he : p ∅ = 0)
    (ha : ∀ A B, Disjoint A B → p (A ∪ B) = p A + p B) :
    ∃ Q : Measure (ι → Bool), ∀ A ∈ squares ι, Q A = p A := by
  let m := squares_ring.addContent_of_union p he (fun _ _ hd => ha _ _ hd)
  refine ⟨m.measure squares_ring.isSetSemiring squares_generate.le (squares_sigma m),?_⟩
  intro A hA
  exact m.measure_eq squares_ring.isSetSemiring squares_generate (squares_sigma m) hA

end FengWangKac.KacProcess
