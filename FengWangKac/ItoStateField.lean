import FengWangKac.ItoOrthonormalField

/-! # Replacing a state-dependent field by its predictable version -/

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

variable {α : Type*} [MeasurableSpace α] [Zero α] {X : ℝ → Ω → α} {f : α → E}

omit [SecondCountableTopology E] in
theorem MaxFamily.state_field [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    (hx : Measurable[predictable ℱ] (state X)) (hf : Measurable f)
    (hp : (fun w => J (f (X w.1 w.2)),M) ∈ S) :
    (J ∘ (f ∘ state X),M) ∈ S := by
  have he (T : ℝ) : (fun w => J (f (X w.1 w.2))) =ᵐ[window Q 0 T] J ∘ (f ∘ state X) := by
    filter_upwards [state_ae X Q T] with w hw
    exact congrArg (fun x => J (f x)) hw.symm
  have hs := h.sound hp
  refine h.modify hp ⟨J.continuous.measurable.comp (hf.comp (measurable_of_predictable hx)),
    fun T ht => (hs.field.integrable T ht).congr ?_⟩ hs.process
      (fun _ _ => EventuallyEq.rfl) (fun T _ => he T)
  filter_upwards [he T] with w hw
  exact congrArg (fun x => ‖x‖^2) hw

end FengWangKac.Ito
