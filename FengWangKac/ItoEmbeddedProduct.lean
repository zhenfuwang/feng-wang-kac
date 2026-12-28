import FengWangKac.ItoEmbeddedSum

/-! # Multiplying integrands in a single block by predictable coefficients -/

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

variable {f : ℝ × Ω → ℝ}

omit [SecondCountableTopology H] [SecondCountableTopology E] in
theorem FiniteEnergy.embed (hu : FiniteEnergy Q u) (J : E →ₗᵢ[ℝ] H) :
    FiniteEnergy Q (J ∘ u) := by
  refine ⟨J.continuous.measurable.comp hu.measurable,?_⟩
  rw [show energy (J ∘ u) = energy u by funext w; simp [energy]]
  exact hu.integrable

theorem Embedded.product [IsFiniteMeasure Q] (hu : Embedded ℱ S J u)
    (h : MaxFamily Q ℱ S) (hf : Measurable[predictable ℱ] f)
    (hi : FiniteEnergy Q (fun w => f w • u w)) :
    Embedded ℱ S J (fun w => f w • u w) := by
  have he : J ∘ (fun w => f w • u w) = fun w => f w • (J ∘ u) w := by
    funext w
    simp only [Function.comp_apply,map_smul]
  have hj := hi.embed J
  rw [he] at hj
  refine ⟨?_,he.symm ▸ hu.attained.product h hf hj⟩
  letI := predictable ℱ
  exact hf.smul hu.measurable

omit [SecondCountableTopology E] [InnerProductSpace ℝ E] in
theorem FiniteEnergy.bounded [IsFiniteMeasure Q] (hm : Measurable u) (hb : ∀ w, ‖u w‖ ≤ c) :
    FiniteEnergy Q u := by
  refine ⟨hm,fun T _ => (integrable_const (c^2)).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with w
  unfold energy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb w) 2

end FengWangKac.Ito
