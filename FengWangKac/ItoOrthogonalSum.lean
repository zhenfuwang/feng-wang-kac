import FengWangKac.ItoGramSchmidt

/-! # Projection onto a finite orthogonal family with possible zero vectors -/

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

theorem line_sum_orthogonal (F : Fin n → E) (hF : Pairwise (fun i j => ⟪F i,F j⟫_ℝ = 0))
    (x : E) (k : Fin n) :
    ⟪x - ∑ i, (ℝ ∙ F i).starProjection x, F k⟫_ℝ = 0 := by
  rw [inner_sub_left,sum_inner,Finset.sum_eq_single k]
  · rw [← inner_sub_left]
    exact starProjection_inner_eq_zero x _ (Submodule.mem_span_singleton_self _)
  · intro i _ hi
    rw [starProjection_singleton,real_inner_smul_left,hF hi,mul_zero]
  simp

theorem line_sum_mem (F : Fin n → E) (x : E) :
    ∑ i, (ℝ ∙ F i).starProjection x ∈ span ℝ (Set.range F) := by
  apply Submodule.sum_mem
  intro i _
  rw [starProjection_singleton]
  exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))

end FengWangKac.Ito
