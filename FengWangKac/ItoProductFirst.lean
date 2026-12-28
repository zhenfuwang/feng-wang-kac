import FengWangKac.ItoProductWindow

/-! # Testing the first process against a weight depending on an independent sample -/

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

theorem Balance.first (h : Balance Q ℱ Z u) (R : Measure Ξ) [IsFiniteMeasure R]
    (hs : 0 ≤ s) (hst : s ≤ t) (hK : Weight (joint ℱ 𝒢) t K)
    (hy : ∀ y, Weight ℱ s (fun x => K (x,y))) :
    (∫ p, K p * Z t p.1 ∂Q.prod R) - (∫ p, K p * Z s p.1 ∂Q.prod R) =
      ∫ w, K w.2 * u (w.1,w.2.1) ∂window (Q.prod R) s t := by
  have hz := h.observable.fst 𝒢
  have i := (hK.mul (hz.weight (hs.trans hst))).integrable (Q.prod R)
  have j := (hK.mul ((hz.weight hs).later hst)).integrable (Q.prod R)
  have k := (hK.local_mul (h.rate.fst R)).interval hs hst
  rw [integral_prod_symm _ i,integral_prod_symm _ j,← integral_sub i.integral_prod_right
    j.integral_prod_right,window_fubini k]
  exact integral_congr_ae (ae_of_all _ fun y => h.eq hs hst (hy y))

end FengWangKac.Ito
