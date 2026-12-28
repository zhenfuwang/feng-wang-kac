import FengWangKac.ItoClosed

/-! # Linear combinations and almost everywhere changes of attained fields -/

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

namespace Attained

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] mΩ in
theorem add (hu : Attained S u) (hv : Attained S v) : Attained S (u + v) := by
  obtain ⟨L,hL⟩ := hu
  obtain ⟨M,hM⟩ := hv
  exact ⟨L+M,S.add_mem hL hM⟩

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] mΩ in
theorem sub (hu : Attained S u) (hv : Attained S v) : Attained S (u - v) := by
  obtain ⟨L,hL⟩ := hu
  obtain ⟨M,hM⟩ := hv
  exact ⟨L-M,S.sub_mem hL hM⟩

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] mΩ in
theorem smul (hu : Attained S u) (c : ℝ) : Attained S (c • u) := by
  obtain ⟨L,hL⟩ := hu
  exact ⟨c • L,S.smul_mem c hL⟩

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] mΩ in
theorem zero (S : Space Ω E) : Attained S 0 := ⟨0,S.zero_mem⟩

omit [BorelSpace E] [SecondCountableTopology E] in
theorem finite (hu : Attained S u) (h : Family Q ℱ S) : FiniteEnergy Q u := by
  obtain ⟨_,hp⟩ := hu
  exact (h hp).field

theorem modify [IsFiniteMeasure Q] (hu : Attained S u) (h : MaxFamily Q ℱ S)
    (hv : Measurable v) (he : ∀ T, 0 ≤ T → u =ᵐ[window Q 0 T] v) : Attained S v := by
  obtain ⟨M,hm⟩ := hu
  have hs := h.sound hm
  have hi : FiniteEnergy Q v := by
    refine ⟨hv,fun T ht => (hs.field.integrable T ht).congr ?_⟩
    filter_upwards [he T ht] with w hw
    change ‖u w‖ ^ 2 = ‖v w‖ ^ 2
    rw [hw]
  exact ⟨M,h.modify hm hi hs.process (fun _ _ => EventuallyEq.rfl) he⟩

end Attained

end FengWangKac.Ito
