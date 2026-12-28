import FengWangKac.ItoBlockSound

/-! # Stability of fixed-time linear identities on independent products -/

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
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p p' : Pair Ω (EuclideanSpace ℝ ι)} {q q' : Pair Ξ (EuclideanSpace ℝ κ)}

omit mΩ mΞ in
theorem combine_linear (p p' : Pair Ω (EuclideanSpace ℝ ι))
    (q q' : Pair Ξ (EuclideanSpace ℝ κ)) (c : ℝ) :
    combine (p + c • p') (q + c • q') = combine p q + c • combine p' q' := by
  apply Prod.ext
  · exact funext fun _ => block_linear _ _ _ _ _
  funext t x
  change p.2 t x.1 + c * p'.2 t x.1 + (q.2 t x.2 + c * q'.2 t x.2) =
    p.2 t x.1 + q.2 t x.2 + c * (p'.2 t x.1 + q'.2 t x.2)
  ring

omit [Fintype ι] [Fintype κ] in
theorem Agrees.combine [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (hp : Agrees Q p p') (hq : Agrees R q q') :
    Agrees (Q.prod R) (Ito.combine p q) (Ito.combine p' q') := by
  refine ⟨by simp only [Ito.combine,hp.1,hq.1],fun t ht => ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hp.2 t ht),
    Measure.quasiMeasurePreserving_snd.ae (hq.2 t ht)] with x hx hy
  exact congrArg₂ (· + ·) hx hy

end FengWangKac.Ito
