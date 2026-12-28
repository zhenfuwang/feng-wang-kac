import FengWangKac.ItoAdaptedLimit

/-! # From fixed times to almost everywhere on a time interval -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

variable {Y : ℕ → ℝ → Ω → ℝ}

theorem AtTimes.window_ae [IsFiniteMeasure Q] (h : AtTimes Q Y M)
    (hy : ∀ n, Process ℱ (Y n)) (hm : Process ℱ M) (hs : 0 ≤ s) (t : ℝ) :
    ∀ᵐ w ∂window Q s t, Tendsto (fun n => Y n w.1 w.2) atTop (𝓝 (M w.1 w.2)) := by
  have he := measurableSet_tendsto_fun (l := (atTop : Filter ℕ))
    (f := fun n => Function.uncurry (Y n)) (fun n => (hy n).joint) hm.joint
  apply (Measure.ae_prod_iff_ae_ae he).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using h r (hs.trans hr.1.le)

end FengWangKac.Ito
