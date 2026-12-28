import FengWangKac.ItoOrthogonalSum

/-! # An explicit formula for the projection onto the row space -/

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

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable [FiniteDimensional ℝ E]

abbrev rowSpace (F : Fin n → E) : Submodule ℝ E := span ℝ (Set.range F)

theorem projection_orthogonal_sum (F : Fin n → E)
    (hF : Pairwise (fun i j => ⟪F i,F j⟫_ℝ = 0)) (x : E) :
    (rowSpace F).starProjection x = ∑ i, (ℝ ∙ F i).starProjection x := by
  refine eq_starProjection_of_mem_of_inner_eq_zero (line_sum_mem F x) ?_
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,rfl⟩ := hy
    exact line_sum_orthogonal F hF x k
  | zero => exact inner_zero_right _
  | add a b _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
  | smul c y _ hy => rw [real_inner_smul_right,hy,mul_zero]

theorem gram_projection (F : Fin n → E) (x : E) :
    (rowSpace F).starProjection x = ∑ i, (ℝ ∙ gramSchmidt ℝ F i).starProjection x := by
  have he : rowSpace (gramSchmidt ℝ F) = rowSpace F := span_gramSchmidt ℝ F
  rw [← he]
  exact projection_orthogonal_sum _ (fun _ _ hij => gramSchmidt_orthogonal ℝ F hij) x

end FengWangKac.Ito
