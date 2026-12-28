import FengWangKac.ItoEndpoint

/-! # Passing from endpoint products to a product rule in expectation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

theorem Endpoints.integral [IsFiniteMeasure Q] {f : ℝ → ℂ} (h : Endpoints Q s t f Y Z u v)
    (hs : 0 ≤ s) (hst : s ≤ t) (hy : Observable ℱ Y) (hz : Observable ℱ Z)
    (py : Paths Q Y) (pz : Paths Q Z)
    (hu : Integrable u (window Q s t)) (hv : Integrable v (window Q s t)) :
    f t - f s = ∫ w, (Y w.1 w.2 * u w + Z w.1 w.2 * v w) ∂window Q s t := by
  have hl := hy.sample_limit py hu hs (left_measurable s t)
    (fun _ _ => hs.trans (clip_mem hst _).1) (fun _ hr => (mesh_tendsto hs hr).1)
  have hr := hz.sample_limit pz hv hs (right_measurable s t)
    (fun _ _ => hs.trans (clip_mem hst _).1) (fun _ he => (mesh_tendsto hs he).2)
  have i : Integrable (fun w => Y w.1 w.2 * u w) (window Q s t) :=
    hy.sample_int hu measurable_id
  have j : Integrable (fun w => Z w.1 w.2 * v w) (window Q s t) :=
    hz.sample_int hv measurable_id
  rw [integral_add i j]
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr (h.mesh hs hst hy hz hu hv))
    (hl.add hr)

end FengWangKac.Ito
