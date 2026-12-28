import FengWangKac.ItoGramProjection

/-! # Predictable projection onto the span of the original rows -/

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

variable [FiniteDimensional ℝ E]

theorem Embedded.row_projection [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    {F : ℝ × Ω → Fin n → E} (hf : ∀ i, Embedded ℱ S J (fun w => F w i)) (x : E) :
    Embedded ℱ S J (fun w => (rowSpace (F w)).starProjection x) := by
  simp_rw [gram_projection]
  have hi : FiniteEnergy Q (fun _ => x) :=
    FiniteEnergy.bounded (c := ‖x‖) measurable_const fun _ => le_rfl
  exact Embedded.sum _ fun i _ =>
    (Embedded.gram h hf i).projection h measurable_const hi

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem row_fixed (F : Fin n → E) (i : Fin n) :
    (rowSpace F).starProjection (F i) = F i :=
  starProjection_eq_self_iff.mpr (subset_span (Set.mem_range_self i))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem projection_inner (K : Submodule ℝ E) (x y : E) :
    ⟪K.starProjection x, K.starProjection y⟫_ℝ +
      ⟪x - K.starProjection x, y - K.starProjection y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have ha := starProjection_inner_eq_zero x _ (K.starProjection_apply_mem y)
  have hb := starProjection_inner_eq_zero y _ (K.starProjection_apply_mem x)
  rw [real_inner_comm] at hb
  rw [inner_sub_right,ha,sub_zero,inner_sub_left]
  rw [inner_sub_right,sub_eq_zero] at hb
  rw [hb]
  ring

end FengWangKac.Ito
