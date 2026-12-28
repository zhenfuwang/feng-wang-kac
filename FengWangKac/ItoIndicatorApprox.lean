import FengWangKac.ItoIndicatorUnion

/-! # Approximation of arbitrary predictable selectors by elementary integrands -/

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

theorem MaxFamily.predictable_indicator [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    (hp : p ∈ S) {A : Set (ℝ × Ω)} (ha : MeasurableSet[predictable ℱ] A) :
    Approximable Q (elementary ℱ p) (A.indicator p.1) := by
  have hf := h.elementary_family hp
  induction A, ha using MeasurableSpace.induction_on_inter
    (show predictable ℱ = MeasurableSpace.generateFrom (rays ℱ) from rfl) (rays_pi ℱ) with
  | empty => simpa using approx_zero hf
  | basic A hA =>
    obtain ⟨a,ha,D,hd,rfl⟩ := hA
    exact Approximable.of_mem hf (elementary_cut p ha hd)
  | compl A hA ih =>
    rw [show Aᶜ.indicator p.1 = p.1 - A.indicator p.1 by
      funext w
      by_cases hw : w ∈ A <;> simp [hw]]
    exact (h.whole hp).sub ih hf
  | iUnion f hfd hfm ih =>
    exact approx_iUnion hf (h.sound hp).field hfd (fun i => predictable_le ℱ _ (hfm i)) ih

end FengWangKac.Ito
