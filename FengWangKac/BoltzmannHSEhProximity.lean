import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Measurable approximations to a closed relation with compact metric target -/

noncomputable section
open TopologicalSpace MeasureTheory Filter Set
open scoped Topology

namespace FengWangKac.Boltzmann.Fisher.Hessian.Selection

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {R : X → Y → Prop}

/-- A closed ball around `y` meets the fiber of `R` over `x`. -/
def Near (R : X → Y → Prop) (x : X) (y : Y) (r : ℝ) : Prop :=
  ∃ z, R x z ∧ dist y z ≤ r

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem near_closed (hr : IsClosed {z : X × Y | R z.1 z.2}) (y : Y) (r : ℝ) :
    IsClosed {x | Near R x y r} := by
  let A := {z : X × Y | R z.1 z.2} ∩ {z : X × Y | dist y z.2 ≤ r}
  have h : IsClosed A :=
    hr.inter (isClosed_le (continuous_const.dist continuous_snd) continuous_const)
  have he : {x | Near R x y r} = Prod.fst '' A := by
    ext x
    constructor
    · rintro ⟨z,hz,hd⟩
      exact ⟨(x,z),⟨hz,hd⟩,rfl⟩
    · rintro ⟨⟨v,z⟩,⟨hz,hd⟩,rfl⟩
      exact ⟨z,hz,hd⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace A h

omit [TopologicalSpace X] [BorelSpace X] [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
private theorem select_index (P : X → ℕ → Prop) (h : ∀ x, ∃ i, P x i)
    (hm : ∀ i, MeasurableSet {x | P x i}) :
    ∃ k : X → ℕ, Measurable k ∧ ∀ x, P x (k x) := by
  classical
  exact ⟨_,measurable_find h hm,fun x => Nat.find_spec (h x)⟩

omit [BorelSpace Y] in
theorem first_approx [Nonempty Y] (hr : IsClosed {z : X × Y | R z.1 z.2})
    (hne : ∀ x, ∃ y, R x y) :
    ∃ u : X → Y, Measurable u ∧ ∀ x, Near R x (u x) 1 := by
  let c := denseSeq Y
  have hc : Measurable c := measurable_of_countable _
  have hh (x : X) : ∃ i, Near R x (c i) 1 := by
    obtain ⟨z,hz⟩ := hne x
    obtain ⟨i,hi⟩ := (denseRange_denseSeq Y).exists_dist_lt z (zero_lt_one : (0:ℝ)<1)
    exact ⟨i,z,hz,(dist_comm _ _).trans_le hi.le⟩
  obtain ⟨k,hk,hi⟩ := select_index _ hh fun i => (near_closed hr _ _).measurableSet
  exact ⟨c ∘ k,hc.comp hk,hi⟩

theorem next_approx [Nonempty Y] (hr : IsClosed {z : X × Y | R z.1 z.2})
    {u : X → Y} (hu : Measurable u) {r s : ℝ} (hs : 0 < s)
    (hne : ∀ x, Near R x (u x) r) :
    ∃ w : X → Y, Measurable w ∧ (∀ x, Near R x (w x) s) ∧ ∀ x, dist (u x) (w x) ≤ r+s := by
  let c := denseSeq Y
  have hc : Measurable c := measurable_of_countable _
  let P (x : X) (i : ℕ) := Near R x (c i) s ∧ dist (u x) (c i) ≤ r+s
  have hh (x : X) : ∃ i, P x i := by
    obtain ⟨z,hz,hd⟩ := hne x
    obtain ⟨i,hi⟩ := (denseRange_denseSeq Y).exists_dist_lt z hs
    exact ⟨i,⟨z,hz,(dist_comm _ _).trans_le hi.le⟩,
      (dist_triangle _ z _).trans (add_le_add hd hi.le)⟩
  have hm (i : ℕ) : MeasurableSet {x | P x i} :=
    (near_closed hr (c i) s).measurableSet.inter
      (measurableSet_le (hu.dist measurable_const) measurable_const)
  obtain ⟨k,hk,hi⟩ := select_index P hh hm
  exact ⟨c ∘ k,hc.comp hk,fun x => (hi x).1, fun x => (hi x).2⟩

end FengWangKac.Boltzmann.Fisher.Hessian.Selection
