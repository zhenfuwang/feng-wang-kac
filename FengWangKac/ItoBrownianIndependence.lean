import FengWangKac.ItoBrownian
import Mathlib.Probability.Independence.Basic

/-! # Independence of all Brownian coordinates and of the observed past -/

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

namespace Brownian

theorem independent_coordinates (h : Brownian Q ℱ W) (hs : 0 ≤ s) (hst : s ≤ t) :
    iIndepFun (fun i x => W i t x - W i s x) Q := by
  letI := h.probability
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i =>
    (((h.process i).measurable t).sub ((h.process i).measurable s)).aemeasurable).mpr ?_
  simp_rw [fun i => h.toGaussianSteps.coordinate hs hst i]
  exact h.toGaussianSteps.law hs hst

theorem independent_past (h : Brownian Q ℱ W) (hs : 0 ≤ s) (hst : s ≤ t)
    {α : Type*} [MeasurableSpace α] {f : Ω → α} (hf : Measurable[ℱ s] f) :
    IndepFun f (stepVector W s t) Q := by
  letI := h.probability
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun A B ha hb => ?_
  have hm := stepVector_measurable h.process s t
  have he := congrArg (fun μ : Measure (ι → ℝ) => μ B) (h.conditional hs hst (hf ha))
  simp only [Measure.map_apply hm hb,Measure.restrict_apply (hm hb),Measure.smul_apply,
    smul_eq_mul] at he
  rw [Set.inter_comm,he,← h.toGaussianSteps.law hs hst,Measure.map_apply hm hb]

end Brownian

end FengWangKac.Ito
