import FengWangKac.ItoSimpleScalar

/-! # Predictable simple coefficients as finite sums of past selectors -/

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

theorem MaxFamily.simple_product [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S) (hp : p ∈ S)
    {f : ℝ × Ω → ℝ} (hm : Measurable[predictable ℱ] f) (hr : (range f).Finite) :
    Approximable Q (elementary ℱ p) (fun w => f w • p.1 w) := by
  classical
  let F := fun c : ℝ => c • ((f ⁻¹' {c}).indicator p.1)
  have he : (fun w => f w • p.1 w) = ∑ c ∈ hr.toFinset, F c := by
    funext w
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (f w) (hr.mem_toFinset.mpr ⟨w,rfl⟩)]
    · simp [F]
    intro c _ hc
    simp [F,Ne.symm hc]
  rw [he]
  exact Approximable.sum (h.elementary_family hp) _ (fun c =>
    (h.predictable_indicator hp (hm (measurableSet_singleton c))).smul c)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem product_difference (x : E) {c d : ℝ} (h : ‖c - d‖ ≤ ‖c‖) :
    ‖c • x - d • x‖^2 ≤ ‖c • x‖^2 := by
  rw [← sub_smul,norm_smul,norm_smul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (norm_nonneg _)) 2

end FengWangKac.Ito
