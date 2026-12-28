import FengWangKac.ItoTestSpace

/-! # A common maximal family containing all stochastic tests -/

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

variable {ι : Type*} [Nonempty ι] {F : ι → Pair Ω E} [IsFiniteMeasure Q]

omit [BorelSpace E] [SecondCountableTopology E]

theorem Tests.family (h : Tests Q ℱ F) : Family Q ℱ h.space := by
  intro p hp
  obtain ⟨hp,i,hi⟩ := (show Represents Q ℱ F p from hp)
  exact hi.sound (h.sound i) hp

theorem Tests.extend (h : Tests Q ℱ F) :
    ∃ S, MaxFamily Q ℱ S ∧ ∀ i, F i ∈ S := by
  obtain ⟨S,hS,hm⟩ := h.family.extend
  exact ⟨S,hm,fun i => hS (h.represents i)⟩

end FengWangKac.Ito
