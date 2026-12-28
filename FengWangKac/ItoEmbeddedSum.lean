import FengWangKac.ItoEmbedding
import FengWangKac.ItoPredictableState

/-! # Finite sums and energy bounds inside an isometric block -/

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

omit [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace H] in
theorem Embedded.sum {ι : Type*} (I : Finset ι) {F : ι → ℝ × Ω → E}
    (hf : ∀ i ∈ I, Embedded ℱ S J (F i)) :
    Embedded ℱ S J (fun w => ∑ i ∈ I, F i w) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Embedded.zero ℱ S J
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      hf j (Finset.mem_insert_of_mem hj))

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Embedded.finite (hu : Embedded ℱ S J u) (h : Family Q ℱ S) : FiniteEnergy Q u := by
  refine ⟨measurable_of_predictable hu.measurable,?_⟩
  rw [show energy u = energy (J ∘ u) by
    funext w
    simp only [energy,Function.comp_apply,LinearIsometry.norm_map]]
  exact (hu.attained.finite h).integrable

omit [SecondCountableTopology E] [InnerProductSpace ℝ E] in
theorem FiniteEnergy.mono_norm (hu : FiniteEnergy Q u) (hv : Measurable v)
    (he : ∀ w, ‖v w‖ ≤ ‖u w‖) : FiniteEnergy Q v := by
  refine ⟨hv,fun T ht => (hu.integrable T ht).mono' (hv.norm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with w
  unfold energy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (he w) 2

end FengWangKac.Ito
