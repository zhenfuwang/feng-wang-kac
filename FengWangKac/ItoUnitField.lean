import FengWangKac.ItoScalarSteps

/-! # Unit directions preserve coefficient energy on every time interval -/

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

def UnitField (Q : Measure Ω) (u : ℝ × Ω → E) : Prop :=
  ∀ T, 0 ≤ T → ∀ᵐ w ∂window Q 0 T, ‖u w‖ = 1

variable {f g : ℝ × Ω → ℝ}

omit [SecondCountableTopology E] [BorelSpace E] [MeasurableSpace E] in
theorem UnitField.error_ae (hu : UnitField Q u) (he : ∀ w, v w = g w • u w)
    (ht : 0 ≤ T) (f : ℝ × Ω → ℝ) :
    (fun w => ‖v w - f w • u w‖^2) =ᵐ[window Q 0 T] fun w => ‖g w - f w‖^2 := by
  filter_upwards [hu T ht] with w hw
  rw [he,← sub_smul,norm_smul,hw,mul_one]

theorem FiniteEnergy.bounded_product (hu : Measurable u)
    (hb : ∀ T, 0 ≤ T → ∀ᵐ w ∂window Q 0 T, ‖u w‖ ≤ c) (hf : FiniteEnergy Q f) :
    FiniteEnergy Q (fun w => f w • u w) := by
  refine ⟨hf.measurable.smul hu,fun T ht => ?_⟩
  refine ((hf.integrable T ht).mul_const (c^2)).mono'
    (((hf.measurable.smul hu).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [hb T ht] with w hw
  unfold energy
  rw [Real.norm_of_nonneg (sq_nonneg _),norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _)

theorem UnitField.product (hu : UnitField Q u) (hm : Measurable u) (hf : FiniteEnergy Q f) :
    FiniteEnergy Q (fun w => f w • u w) :=
  FiniteEnergy.bounded_product hm
    (fun T ht => (hu T ht).mono fun _ hw => hw.le) hf

end FengWangKac.Ito
