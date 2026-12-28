import FengWangKac.ItoCut

/-! # Local square integrability of the cut field -/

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

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem FiniteEnergy.cut (h : FiniteEnergy Q p.1) (a : ℝ) (hd : MeasurableSet D) :
    FiniteEnergy Q (Ito.cut a D p).1 := by
  have hm := measurableSet_Ioi (a := a) |>.prod hd
  refine ⟨h.measurable.indicator hm,?_⟩
  have he : energy (Ito.cut a D p).1 = (Ioi a ×ˢ D).indicator (energy p.1) := by
    funext w
    by_cases hw : w ∈ Ioi a ×ˢ D
    · simp [energy,Ito.cut,hw]
    simp [energy,Ito.cut,hw]
  rw [he]
  exact fun T ht => (h.integrable T ht).indicator hm

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem FiniteEnergy.damping (h : FiniteEnergy Q u) (hm : Process ℱ M) :
    Local Q (Ito.damping M (energy u)) := by
  have hi : Local Q (fun w => (energy u w : ℂ)) := fun T ht => (h.integrable T ht).ofReal
  apply hm.phase.local_mul
  intro T ht
  exact (hi T ht).neg.div_const _

end FengWangKac.Ito
