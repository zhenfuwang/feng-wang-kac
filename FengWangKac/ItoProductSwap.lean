import FengWangKac.ItoProductWindow

/-! # Coordinate swaps on product filtrations and product time integrals -/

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

theorem Weight.swap (h : Weight (joint ℱ 𝒢) t K) :
    Weight (joint 𝒢 ℱ) t (fun p => K p.swap) := by
  have hm : Measurable[(𝒢 t).prod (ℱ t),(ℱ t).prod (𝒢 t)] Prod.swap := by
    letI := ℱ t
    letI := 𝒢 t
    exact measurable_swap
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.past.comp hm,C,fun _ => hC _⟩

theorem swap_integral (Q : Measure Ω) (R : Measure Ξ) [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (K : Ω × Ξ → ℂ) :
    (∫ p, K p.swap ∂R.prod Q) = ∫ p, K p ∂Q.prod R :=
  Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding K

theorem swap_integral_time (Q : Measure Ω) (R : Measure Ξ) [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (s t : ℝ) (F : ℝ × (Ω × Ξ) → ℂ) :
    (∫ w, F (w.1,w.2.swap) ∂window (R.prod Q) s t) = ∫ w, F w ∂window (Q.prod R) s t :=
  (swap_window R Q s t).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm).measurableEmbedding F

end FengWangKac.Ito
