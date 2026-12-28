import FengWangKac.ItoEmbeddedProduct

/-! # Predictable orthogonal projection onto a possibly vanishing direction -/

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

theorem measurable_inner_real {α : Type*} [MeasurableSpace α] {a b : α → E}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun x => ⟪a x, b x⟫_ℝ) :=
  (continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp (ha.prodMk hb)

theorem Embedded.projection [IsFiniteMeasure Q] (hu : Embedded ℱ S J u)
    (h : MaxFamily Q ℱ S) (hv : Measurable[predictable ℱ] v) (hi : FiniteEnergy Q v) :
    Embedded ℱ S J (fun w => (ℝ ∙ u w).starProjection (v w)) := by
  let f := fun w => ⟪u w, v w⟫_ℝ / ‖u w‖^2
  have hf : Measurable[predictable ℱ] f := by
    letI := predictable ℱ
    exact (measurable_inner_real hu.measurable hv).div (hu.measurable.norm.pow_const 2)
  have he : (fun w => (ℝ ∙ u w).starProjection (v w)) = fun w => f w • u w :=
    funext fun w => starProjection_singleton ℝ _
  rw [he]
  apply hu.product h hf
  refine hi.mono_norm ((measurable_of_predictable hf).smul
    (measurable_of_predictable hu.measurable)) ?_
  exact fun w => (congrArg norm (congrFun he.symm w)).trans_le
    (norm_starProjection_apply_le _ _)

end FengWangKac.Ito
