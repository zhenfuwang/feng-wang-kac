import FengWangKac.ItoIndependent

/-! # Quadratic rates add under independent summation -/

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

variable {M : ℝ → Ω → ℝ} {L : ℝ → Ξ → ℝ} {e : ℝ × Ω → ℝ} {f : ℝ × Ξ → ℝ}

theorem Balance.independent_phase [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (h : Balance Q ℱ (wave M) (damping M e)) (g : Balance R 𝒢 (wave L) (damping L f))
    (hm : ∀ᵐ x ∂Q, ContinuousOn (fun r => M r x) (Ici 0))
    (hl : ∀ᵐ y ∂R, ContinuousOn (fun r => L r y) (Ici 0)) :
    Balance (Q.prod R) (joint ℱ 𝒢)
      (wave (fun r p => M r p.1 + L r p.2))
      (damping (fun r p => M r p.1 + L r p.2) (fun w => e (w.1,w.2.1) + f (w.1,w.2.2))) := by
  have he : wave (fun r (p : Ω × Ξ) => M r p.1 + L r p.2) =
      fun r p => wave M r p.1 * wave L r p.2 := funext fun _ => funext fun _ => phase_add _ _
  rw [he]
  refine (h.independent g (wave_paths hm) (wave_paths hl)).congr_rate
    (fun _ _ => ae_of_all _ fun w => ?_)
  simp only [damping,he,Complex.ofReal_add]
  ring

end FengWangKac.Ito
