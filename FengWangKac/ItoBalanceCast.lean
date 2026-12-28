import FengWangKac.ItoBalanceLinear

/-! # Extension from real weights to complex weights -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

theorem RealEvolution.complex [IsFiniteMeasure Q] (h : RealEvolution Q ℱ X d)
    (ho : Observable ℱ (fun t x => (X t x : ℂ))) (hi : Local Q d) :
    Balance Q ℱ (fun t x => (X t x : ℂ)) (fun w => (d w : ℂ)) := by
  have hd : Local Q (fun w => (d w : ℂ)) := fun T ht => (hi T ht).ofReal
  refine ⟨ho,hd,?_⟩
  intro s t hs hst H hh
  obtain ⟨B,hB⟩ := hh.bound
  have i := ho.integrable_mul (Q := Q) hh hs hst
  have j := ho.integrable_mul (Q := Q) hh hs le_rfl
  have k := (hh.local_mul hd).interval hs hst
  apply Complex.ext
  · rw [Complex.sub_re,integral_weight_re i,integral_weight_re j,
      integral_weight_re (f := d) (H := fun w : ℝ × Ω => H w.2) k]
    exact h hs hst (Complex.continuous_re.measurable.comp hh.past)
      (fun x => (Complex.abs_re_le_norm _).trans (hB x))
  rw [Complex.sub_im,integral_weight_im i,integral_weight_im j,
    integral_weight_im (f := d) (H := fun w : ℝ × Ω => H w.2) k]
  exact h hs hst (Complex.continuous_im.measurable.comp hh.past)
    (fun x => (Complex.abs_im_le_norm _).trans (hB x))

end FengWangKac.Ito
