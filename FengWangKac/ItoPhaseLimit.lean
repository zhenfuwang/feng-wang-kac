import FengWangKac.ItoFieldLimit

/-! # Convergence of weighted phases at fixed times -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

variable {Y : ℕ → ℝ → Ω → ℝ}

theorem AtTimes.weighted [IsFiniteMeasure Q] (h : AtTimes Q Y M)
    (hy : ∀ n, Process ℱ (Y n)) (hs : 0 ≤ s) (hst : s ≤ t) (hh : Weight ℱ s H) :
    Tendsto (fun n => ∫ x, H x * wave (Y n) t x ∂Q)
      atTop (𝓝 (∫ x, H x * wave M t x ∂Q)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
    (fun n => ((hy n).phase.integrable_mul hh hs hst).aestronglyMeasurable)
    (hh.integrable Q).norm ?_ ?_
  · intro n
    filter_upwards with x
    simp only [wave,norm_mul,norm_phase,mul_one,le_refl]
  filter_upwards [h t (hs.trans hst)] with x hx
  exact ((continuous_phase.tendsto _).comp hx).const_mul _

end FengWangKac.Ito
