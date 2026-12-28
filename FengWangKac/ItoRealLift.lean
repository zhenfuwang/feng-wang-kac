import FengWangKac.ItoIndependentPhase

/-! # An expectation identity for the real and imaginary parts of a weight -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

theorem integral_weight_re {f : Ω → ℝ}
    (h : Integrable (fun x => H x * (f x : ℂ)) Q) :
    (∫ x, H x * (f x : ℂ) ∂Q).re = ∫ x, (H x).re * f x ∂Q := by
  have he := Complex.reCLM.integral_comp_comm h
  change (∫ x, (H x * (f x : ℂ)).re ∂Q) = _ at he
  simpa using he.symm

theorem integral_weight_im {f : Ω → ℝ}
    (h : Integrable (fun x => H x * (f x : ℂ)) Q) :
    (∫ x, H x * (f x : ℂ) ∂Q).im = ∫ x, (H x).im * f x ∂Q := by
  have he := Complex.imCLM.integral_comp_comm h
  change (∫ x, (H x * (f x : ℂ)).im ∂Q) = _ at he
  simpa using he.symm

def RealEvolution (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (X : ℝ → Ω → ℝ)
    (d : ℝ × Ω → ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ ⦃h : Ω → ℝ⦄, Measurable[ℱ s] h →
    ∀ ⦃B : ℝ⦄, (∀ x, |h x| ≤ B) →
    (∫ x, h x * X t x ∂Q) - (∫ x, h x * X s x ∂Q) = ∫ w, h w.2 * d w ∂window Q s t

end FengWangKac.Ito
