import FengWangKac.ItoProductPast

/-! # Lifting adapted observables to independent product spaces -/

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

theorem Observable.fst (h : Observable ℱ Z) (𝒢 : Filtration ℝ mΞ) :
    Observable (Ito.joint ℱ 𝒢) (fun t x => Z t x.1) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)),
    fun _ ht => ((h.weight ht).fst 𝒢).past,C,fun _ _ => hC _ _⟩

theorem Observable.snd (h : Observable 𝒢 U) (ℱ : Filtration ℝ mΩ) :
    Observable (Ito.joint ℱ 𝒢) (fun t x => U t x.2) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
    fun _ ht => ((h.weight ht).snd ℱ).past,C,fun _ _ => hC _ _⟩

theorem Paths.fst (h : Paths Q Z) (R : Measure Ξ) :
    Paths (Q.prod R) (fun t x => Z t x.1) :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem Paths.snd (h : Paths R U) (Q : Measure Ω) :
    Paths (Q.prod R) (fun t x => U t x.2) :=
  Measure.quasiMeasurePreserving_snd.ae h

end FengWangKac.Ito
