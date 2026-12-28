import FengWangKac.ItoFactorEndpoints

/-! # Product rule for a balance and an adapted primitive -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}

theorem Balance.factor [IsFiniteMeasure Q] (h : Balance Q ℱ Z u) (hz : Paths Q Z)
    (g : Primitive Q ℱ Y v) : Balance Q ℱ (fun r x => Y r x * Z r x)
      (fun w => Y w.1 w.2 * u w + Z w.1 w.2 * v w) := by
  refine ⟨g.observable.mul h.observable,
    (g.observable.local_mul h.rate).add (h.observable.local_mul g.rate),?_⟩
  intro s t hs hst H hh
  rw [(h.factor_endpoints g hs hh t).integral hs hst g.observable h.observable
    g.paths hz ((hh.local_mul h.rate).interval hs hst) ((hh.local_mul g.rate).interval hs hst)]
  apply integral_congr_ae
  filter_upwards with w
  ring

end FengWangKac.Ito
