import FengWangKac.ItoProjection

/-! # Normalization of predictable directions including rank drops -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]
  {u v : ℝ × Ω → E} {S : Space Ω H} {J : E →ₗᵢ[ℝ] H} {n : ℕ}
open InnerProductSpace Submodule

theorem Embedded.normalize [IsFiniteMeasure Q] (hu : Embedded ℱ S J u)
    (h : MaxFamily Q ℱ S) : Embedded ℱ S J (fun w => ‖u w‖⁻¹ • u w) := by
  have hf : Measurable[predictable ℱ] (fun w => ‖u w‖⁻¹) := by
    letI := predictable ℱ
    exact hu.measurable.norm.inv
  refine hu.product h hf (FiniteEnergy.bounded (c := 1)
    ((measurable_of_predictable hf).smul (measurable_of_predictable hu.measurable)) ?_)
  intro w
  by_cases hw : u w = 0
  · simp [hw]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

end FengWangKac.Ito
