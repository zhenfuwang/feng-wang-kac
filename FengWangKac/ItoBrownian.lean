import FengWangKac.ItoGridDriver

/-! # Construction of continuous Brownian drivers in the same integral family -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}
variable {ι : Type*} [Fintype ι] {U : ι → ℝ × Ω → E} {W : ι → ℝ → Ω → ℝ}
  {H : Ω → ℂ}
open ProbabilityTheory
open scoped NNReal

/-- Standard vector Brownian motion relative to the filtration on
nonnegative times. The product law is required on every past event. -/
structure Brownian (Q : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (W : ι → ℝ → Ω → ℝ) : Prop extends GaussianSteps Q ℱ W where
  probability : IsProbabilityMeasure Q
  paths : ∀ᵐ x ∂Q, ∀ i, ContinuousOn (fun t => W i t x) (Ici 0)

theorem MaxFamily.brownian [IsProbabilityMeasure Q] (h : MaxFamily Q ℱ S)
    (ha : ∀ i, Attained S (U i)) (ho : OrthonormalField Q U) :
    ∃ W, Brownian Q ℱ W ∧ ∀ i, (U i,W i) ∈ S := by
  choose W hw using ha
  have hg := h.1.gaussian hw ho
  have hi (i : ι) : (U i,gridVersion (W i)) ∈ S :=
    h.modify (hw i) (h.sound (hw i)).field (hg.process i).grid
      (fun _ ht => hg.version_eq i ht) (fun _ _ => EventuallyEq.rfl)
  exact ⟨fun i => gridVersion (W i),
    ⟨h.1.gaussian hi ho,inferInstance,ae_all_iff.mpr hg.version_continuous⟩,hi⟩

end FengWangKac.Ito
