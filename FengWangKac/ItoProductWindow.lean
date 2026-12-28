import FengWangKac.ItoProductObservable

/-! # Lifting integrable random rates and exchanging independent coordinates -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {R : Measure Ξ}
  {𝒢 : Filtration ℝ mΞ} {U : ℝ → Ξ → ℂ} {d : ℝ × Ξ → ℂ}
  {K : Ω × Ξ → ℂ}

variable [IsFiniteMeasure Q] [IsFiniteMeasure R]

theorem Local.fst (h : Local Q u) (R : Measure Ξ) [IsFiniteMeasure R] :
    Local (Q.prod R) (fun w => u (w.1,w.2.1)) := by
  intro T ht
  have i := (h T ht).comp_fst R
  exact (measurePreserving_prodAssoc _ _ _).symm.integrable_comp_of_integrable i

theorem swap_window (Q : Measure Ω) (R : Measure Ξ) [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (s t : ℝ) : MeasurePreserving (Prod.map id Prod.swap)
      (window (Q.prod R) s t) (window (R.prod Q) s t) :=
  (MeasurePreserving.id _).prod Measure.measurePreserving_swap

theorem Local.snd (h : Local R d) (Q : Measure Ω) [IsFiniteMeasure Q] :
    Local (Q.prod R) (fun w => d (w.1,w.2.2)) := by
  intro T ht
  exact (swap_window Q R 0 T).integrable_comp_of_integrable (h.fst Q T ht)

theorem window_fubini {g : ℝ × (Ω × Ξ) → ℂ} (hi : Integrable g (window (Q.prod R) s t)) :
    (∫ w, g w ∂window (Q.prod R) s t) =
      ∫ y, ∫ w, g (w.1,w.2,y) ∂window Q s t ∂R := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Ioc s t)) Q R
  rw [← hp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding g]
  exact integral_prod_symm _ (hp.integrable_comp_of_integrable hi)

end FengWangKac.Ito
