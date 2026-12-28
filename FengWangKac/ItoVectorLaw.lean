import FengWangKac.ItoGaussianVector

/-! # Identification of the conditional law even on zero-probability events -/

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

theorem vector_law [IsFiniteMeasure Q] {X : Ω → ι → ℝ} (hx : Measurable X)
    (hr : 0 ≤ r)
    (he : ∀ a : ι → ℝ, (∫ x in D, phase (∑ i, a i * X x i) ∂Q) =
      (Q.real D : ℂ) * Complex.exp ((r:ℂ) * (-((∑ i, (a i)^2 : ℝ) : ℂ) / 2))) :
    (Q.restrict D).map X = Q D • normalVector ι r := by
  letI : IsFiniteMeasure (Q D • normalVector ι r) := ⟨by
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact measure_lt_top _ _⟩
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext a
  rw [MeasurableEquiv.coe_toLp,vector_map_phase _ hx,he,Measure.map_smul]
  rw [charFun_apply,integral_smul_measure,Complex.real_smul,← charFun_apply,gaussian_characteristic hr]
  rfl

omit [Fintype ι] in
theorem stepVector_measurable (h : ∀ i, Process ℱ (W i)) (s t : ℝ) :
    Measurable (stepVector W s t) :=
  measurable_pi_iff.mpr fun i => ((h i).measurable t).sub ((h i).measurable s)

end FengWangKac.Ito
