import FengWangKac.ItoNormalize

/-! # Predictable Gram–Schmidt orthogonalization in a common integral family -/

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

variable {F : ℝ × Ω → Fin n → E} [IsFiniteMeasure Q]

theorem Embedded.gram (h : MaxFamily Q ℱ S)
    (hf : ∀ i, Embedded ℱ S J (fun w => F w i)) (k : Fin n) :
    Embedded ℱ S J (fun w => gramSchmidt ℝ (F w) k) := by
  have hw : WellFounded ((· < ·) : Fin n → Fin n → Prop) := wellFounded_lt
  induction k using hw.induction with
  | h k ih =>
    simp_rw [gramSchmidt_def ℝ _ k]
    refine (hf k).sub (Embedded.sum _ fun i hi => ?_)
    exact (ih i (Finset.mem_Iio.mp hi)).projection h (hf k).measurable ((hf k).finite h.1)

theorem Embedded.gram_unit (h : MaxFamily Q ℱ S)
    (hf : ∀ i, Embedded ℱ S J (fun w => F w i)) (k : Fin n) :
    Embedded ℱ S J (fun w => gramSchmidtNormed ℝ (F w) k) :=
  (Embedded.gram h hf k).normalize h

end FengWangKac.Ito
