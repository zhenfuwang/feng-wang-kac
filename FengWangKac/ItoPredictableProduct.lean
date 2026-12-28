import FengWangKac.ItoSimpleProduct

/-! # Closure under unbounded predictable coefficients with finite energy -/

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

variable [IsFiniteMeasure Q] {f : ℝ × Ω → ℝ}

theorem MaxFamily.approx_mul (h : MaxFamily Q ℱ S) (hp : p ∈ S)
    (hf : Measurable[predictable ℱ] f) (hu : FiniteEnergy Q (fun w => f w • p.1 w)) :
    Approximable Q (elementary ℱ p) (fun w => f w • p.1 w) := by
  obtain ⟨F,hm,hr,ht,hb⟩ := @simple_scalar _ (predictable ℱ) f hf
  exact Approximable.dominated (h.elementary_family hp)
    (fun n => h.simple_product hp (hm n) (hr n)) hu
    (fun w => (ht w).smul tendsto_const_nhds) hu.integrable
    (fun n w => product_difference _ (hb n w))

theorem Attained.product (hu : Attained S u) (h : MaxFamily Q ℱ S)
    (hf : Measurable[predictable ℱ] f) (hi : FiniteEnergy Q (fun w => f w • u w)) :
    Attained S (fun w => f w • u w) := by
  obtain ⟨M,hM⟩ := hu
  exact h.of_elementary hM hi (h.approx_mul hM hf hi).approx

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] mΩ [IsFiniteMeasure Q] in
theorem Attained.sum {ι : Type*} (I : Finset ι) {F : ι → ℝ × Ω → E}
    (hf : ∀ i, Attained S (F i)) : Attained S (∑ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Attained.zero S
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

end FengWangKac.Ito
