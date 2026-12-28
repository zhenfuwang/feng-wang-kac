import FengWangKac.ItoVectorLaw

/-! # Independent Gaussian coordinates and independence of the whole past -/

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

/-- The full vector increment on every past event has the product
Gaussian law multiplied by the probability of that event. -/
structure GaussianSteps (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (W : ι → ℝ → Ω → ℝ) : Prop where
  process : ∀ i, Process ℱ (W i)
  conditional : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ ⦃D⦄, MeasurableSet[ℱ s] D →
    (Q.restrict D).map (stepVector W s t) = Q D • normalVector ι (t-s)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Family.gaussian [IsFiniteMeasure Q] (h : Family Q ℱ S)
    (hp : ∀ i, (U i,W i) ∈ S) (ho : OrthonormalField Q U) : GaussianSteps Q ℱ W := by
  have hm : ∀ i, Process ℱ (W i) := fun i => (h (hp i)).process
  exact ⟨hm,fun _ _ hs hst _ hd => vector_law (stepVector_measurable hm _ _)
    (sub_nonneg.mpr hst) (h.event_phase hp ho hs hst hd)⟩

theorem GaussianSteps.law [IsProbabilityMeasure Q] (h : GaussianSteps Q ℱ W)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Q.map (stepVector W s t) = normalVector ι (t-s) := by
  simpa using h.conditional hs hst MeasurableSet.univ

theorem GaussianSteps.coordinate [IsProbabilityMeasure Q] (h : GaussianSteps Q ℱ W)
    (hs : 0 ≤ s) (hst : s ≤ t) (i : ι) :
    Q.map (fun x => W i t x - W i s x) = gaussianReal 0 (t-s).toNNReal := by
  have he := (measurePreserving_eval (fun _ : ι => gaussianReal 0 (t-s).toNNReal) i).map_eq
  rw [← show Q.map (stepVector W s t) = Measure.pi _ from h.law hs hst,
    Measure.map_map (measurable_pi_apply i) (stepVector_measurable h.process s t)] at he
  exact he

end FengWangKac.Ito
