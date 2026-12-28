import FengWangKac.ItoTelescope

/-! # Dominated convergence for time samples of continuous observables -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

variable {f : ℕ → ℝ → ℝ}

theorem Observable.sample_int (h : Observable ℱ Z) (hu : Integrable u (window Q s t))
    {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun w => Z (g w.1) w.2 * u w) (window Q s t) := by
  obtain ⟨C,hC⟩ := h.bound
  exact hu.bdd_mul (h.sample hg).aestronglyMeasurable ⟨C,fun _ => hC _ _⟩

theorem Observable.sample_limit (h : Observable ℱ Z) (hz : Paths Q Z)
    (hu : Integrable u (window Q s t)) (hs : 0 ≤ s)
    (hf : ∀ n, Measurable (f n)) (hp : ∀ n r, 0 ≤ f n r)
    (he : ∀ r ∈ Icc s t, Tendsto (fun n => f n r) atTop (𝓝 r)) :
    Tendsto (fun n => ∫ w, Z (f n w.1) w.2 * u w ∂window Q s t) atTop
      (𝓝 (∫ w, Z w.1 w.2 * u w ∂window Q s t)) := by
  obtain ⟨C,hC⟩ := h.bound
  refine tendsto_integral_of_dominated_convergence (fun w => C * ‖u w‖)
    (fun n => (h.sample_int hu (hf n)).aestronglyMeasurable) (hu.norm.const_mul C) ?_ ?_
  · intro n
    filter_upwards with w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)
  filter_upwards [window_sample hz,window_time Q s t] with w hw hr
  have hd := hw w.1 (hs.trans hr.1.le)
  have ht : Tendsto (fun n => f n w.1) atTop (𝓝[Ici 0] w.1) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨he _ (Ioc_subset_Icc_self hr),Eventually.of_forall fun n => hp n _⟩
  exact (hd.tendsto.comp ht).mul_const _

end FengWangKac.Ito
