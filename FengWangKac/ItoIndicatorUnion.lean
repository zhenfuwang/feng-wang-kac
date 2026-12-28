import FengWangKac.ItoIndicator

/-! # Passage from disjoint finite to countable unions of elementary selectors -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

variable {A : ℕ → Set (ℝ × Ω)}

omit [BorelSpace E] [SecondCountableTopology E] in
theorem approx_zero (h : Family Q ℱ S) : Approximable Q S (0 : ℝ × Ω → E) :=
  Approximable.of_mem h S.zero_mem

theorem approx_finset_union (h : Family Q ℱ S) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hf : ∀ n, Approximable Q S ((A n).indicator u)) (I : Finset ℕ) :
    Approximable Q S ((⋃ i ∈ I, A i).indicator u) := by
  induction I using Finset.induction_on with
  | empty => simpa using approx_zero h
  | @insert i I hi ih =>
    have he : Disjoint (A i) (⋃ j ∈ I, A j) := by
      refine Set.disjoint_left.mpr fun w hw hb => ?_
      obtain ⟨j,hj,hj'⟩ := Set.mem_iUnion₂.mp hb
      exact Set.disjoint_left.mp (hd (show i ≠ j from fun h => hi (h.symm ▸ hj))) hw hj'
    rw [Finset.set_biUnion_insert,Set.indicator_union_of_disjoint he]
    exact (hf i).add ih h

theorem approx_iUnion (h : Family Q ℱ S) (hu : FiniteEnergy Q u)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hm : ∀ i, MeasurableSet (A i))
    (hf : ∀ n, Approximable Q S ((A n).indicator u)) :
    Approximable Q S ((⋃ i, A i).indicator u) := by
  refine Approximable.dominated h (fun n => approx_finset_union h hd hf (Finset.range n))
    (hu.indicator (MeasurableSet.iUnion hm)) ?_ hu.integrable (fun _ w => indicator_diff _ _ _ w)
  intro w
  refine tendsto_const_nhds.congr' ?_
  by_cases hw : w ∈ ⋃ i, A i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (indicator_of_mem hw u).trans (indicator_of_mem
      (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hn,hi⟩) u).symm
  filter_upwards with n
  have he : w ∉ ⋃ i ∈ Finset.range n, A i := by
    rintro h
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h
    exact hw (mem_iUnion.mpr ⟨i,hi⟩)
  exact (indicator_of_notMem hw u).trans (indicator_of_notMem he u).symm

end FengWangKac.Ito
