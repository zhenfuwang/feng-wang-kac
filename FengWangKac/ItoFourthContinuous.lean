import FengWangKac.ItoFourthYoung

/-! # Continuity and attainment of the maximal bounded fourth moment -/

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

def fourthMean (Q : Measure Ω) (M : ℝ → Ω → ℝ) (r t : ℝ) :=
  ∫ x, sineFourth r (M t x) ∂Q

variable [IsFiniteMeasure Q]
omit [BorelSpace E] [SecondCountableTopology E]

theorem Family.fourth_continuous (h : Family Q ℱ S) (hp : p ∈ S)
    (hz : p.2 s = 0) (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 < r) :
    ContinuousOn (fourthMean Q p.2 r) (Icc s t) := by
  have hi := ((h hp).fourth_rate r).interval hs hst
  have hc := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hi.integral_prod_left) left_mem_uIcc
  rw [uIcc_of_le hst] at hc
  refine hc.congr fun u hu => ?_
  exact (h.fourth_interval hp hz hs hu.1 hr).trans
    (window_integral hu.1 (((h hp).fourth_rate r).interval hs hu.1))

theorem Family.peak_fourth (h : Family Q ℱ S) (hp : p ∈ S)
    (hz : p.2 s = 0) (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 < r) :
    ∃ b ∈ Icc s t, ∀ a ∈ Icc s t, fourthMean Q p.2 r a ≤ fourthMean Q p.2 r b :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hst)
    (h.fourth_continuous hp hz hs hst hr)

end FengWangKac.Ito
