import FengWangKac.ItoGaussianFourth
import FengWangKac.KacGridFixed
import FengWangKac.KacGridContinuity

/-! # Gaussian increments meet the grid continuity criterion -/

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

theorem GaussianSteps.fourth [IsProbabilityMeasure Q] (h : GaussianSteps Q ℱ W)
    (i : ι) : KacProcess.FourthModulus Q (W i) := by
  refine ⟨fourthConstant,fourthConstant_nonneg,?_⟩
  intro s t δ hs hst hd hd' ht
  let Y := fun x => W i t x - W i s x
  have hy : Measurable Y := ((h.process i).measurable t).sub ((h.process i).measurable s)
  have hm : Q.map Y = gaussianReal 0 (t-s).toNNReal := h.coordinate hs hst i
  have hf : Measurable (fun x : ℝ => x^4) := by fun_prop
  constructor
  · exact (integrable_map_measure hf.aestronglyMeasurable hy.aemeasurable).mp
      (by rw [hm]; exact fourth_integrable _)
  have he := integral_map (μ := Q) hy.aemeasurable hf.aestronglyMeasurable
  rw [hm,fourth_scaling (sub_nonneg.mpr hst)] at he
  refine he.symm.trans_le ?_
  rw [sq,mul_assoc,mul_comm (t-s) fourthConstant]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ht.trans (pow_le_of_le_one hd.le hd' (by decide))) fourthConstant_nonneg) (sub_nonneg.mpr hst)

end FengWangKac.Ito
