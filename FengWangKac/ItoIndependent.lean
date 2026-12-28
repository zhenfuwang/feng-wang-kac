import FengWangKac.ItoIndependentEndpoints

/-! # Product rule for independent continuous observables -/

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

theorem Balance.independent [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (h : Balance Q ℱ Z u) (g : Balance R 𝒢 U d) (hz : Paths Q Z) (hu : Paths R U) :
    Balance (Q.prod R) (joint ℱ 𝒢) (fun r p => Z r p.1 * U r p.2)
      (fun w => Z w.1 w.2.1 * d (w.1,w.2.2) + U w.1 w.2.2 * u (w.1,w.2.1)) := by
  have ho := h.observable.fst 𝒢
  have hp := g.observable.snd ℱ
  have i := h.rate.fst R
  have j := g.rate.snd Q
  refine ⟨ho.mul hp,(ho.local_mul j).add (hp.local_mul i),?_⟩
  intro s t hs hst K hk
  rw [(h.independent_endpoints g hs hk t).integral hs hst ho hp
    (hz.fst R) (hu.snd Q) ((hk.local_mul j).interval hs hst) ((hk.local_mul i).interval hs hst)]
  apply integral_congr_ae
  filter_upwards with w
  ring

end FengWangKac.Ito
