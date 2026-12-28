import FengWangKac.ItoCompensation

/-! # The centered conditional characteristic balance for a real process -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

theorem Balance.centered [IsFiniteMeasure Q]
    (h : Balance Q ℱ (wave X) (waveGenerator X d e))
    (hx : ∀ᵐ x ∂Q, ContinuousOn (fun t => X t x) (Ici 0))
    (hm : Measurable[ℱ 0] (X 0)) (hd : Rate Q ℱ d) :
    Balance Q ℱ (wave (compensated X d)) (damping (compensated X d) e) := by
  have hw : Weight ℱ 0 (fun x => phase (-X 0 x)) :=
    ⟨measurable_phase.comp hm.neg,1,fun x => (norm_phase _).le⟩
  have hf := (h.compensate (wave_paths hx) hd).initial_mul hw
  have he : wave (compensated X d) =
      (fun t x => phase (-X 0 x) * wave (fun r y => X r y - driftIntegral d r y) t x) := by
    funext t x
    simp only [wave,compensated,← phase_add]
    congr 1
    ring
  rw [he]
  refine hf.congr_rate (fun T _ => ae_of_all _ fun w => ?_)
  simp only [damping,he,mul_assoc]

theorem Rate.compensated_continuous [IsFiniteMeasure Q] (h : Rate Q ℱ d)
    (hx : ∀ᵐ x ∂Q, ContinuousOn (fun t => X t x) (Ici 0)) :
    ∀ᵐ x ∂Q, ContinuousOn (fun t => compensated X d t x) (Ici 0) := by
  filter_upwards [hx,h.continuous] with x hc he
  exact (hc.sub continuousOn_const).sub he

end FengWangKac.Ito
