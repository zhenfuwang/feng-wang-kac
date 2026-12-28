import FengWangKac.ItoProductFirst
import FengWangKac.ItoProductSwap

/-! # Testing the second process with an independent terminal weight -/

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

theorem Balance.second [IsFiniteMeasure R] (h : Balance R 𝒢 U d)
    (Q : Measure Ω) [IsFiniteMeasure Q] (hs : 0 ≤ s) (hst : s ≤ t)
    (hK : Weight (joint ℱ 𝒢) t K) (hx : ∀ x, Weight 𝒢 s (fun y => K (x,y))) :
    (∫ p, K p * U t p.2 ∂Q.prod R) - (∫ p, K p * U s p.2 ∂Q.prod R) =
      ∫ w, K w.2 * d (w.1,w.2.2) ∂window (Q.prod R) s t := by
  rw [← swap_integral Q R (fun p => K p * U t p.2),
    ← swap_integral Q R (fun p => K p * U s p.2),← swap_integral_time]
  exact h.first Q hs hst hK.swap hx

end FengWangKac.Ito
