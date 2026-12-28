import FengWangKac.ItoElementary

/-! # Every elementary integral belongs to the same maximal family -/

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

variable [IsFiniteMeasure Q]

theorem MaxFamily.elementary_le (h : MaxFamily Q ℱ S) (hp : p ∈ S) :
    elementary ℱ p ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,D,hd,rfl⟩
  exact h.cut hp ha hd

theorem MaxFamily.elementary_family (h : MaxFamily Q ℱ S) (hp : p ∈ S) :
    Family Q ℱ (elementary ℱ p) :=
  fun _ hq => h.sound (h.elementary_le hp hq)

theorem MaxFamily.of_elementary (h : MaxFamily Q ℱ S) (hp : p ∈ S)
    (hu : FiniteEnergy Q u) (ha : Approx Q (elementary ℱ p) u) : Attained S u := by
  apply h.attained hu
  intro T ht ε hε
  obtain ⟨q,hq,he⟩ := ha T ht ε hε
  exact ⟨q,h.elementary_le hp hq,he⟩

end FengWangKac.Ito
