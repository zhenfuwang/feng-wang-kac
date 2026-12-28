import FengWangKac.ItoCentered

/-! # Product filtrations and sections of past tests -/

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

def joint (ℱ : Filtration ℝ mΩ) (𝒢 : Filtration ℝ mΞ) :
    Filtration ℝ (mΩ.prod mΞ) where
  seq t := (ℱ t).prod (𝒢 t)
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (ℱ.mono h))
    (MeasurableSpace.comap_mono (𝒢.mono h))
  le' t := sup_le_sup (MeasurableSpace.comap_mono (ℱ.le t))
    (MeasurableSpace.comap_mono (𝒢.le t))

theorem Weight.fst (h : Weight ℱ t H) (𝒢 : Filtration ℝ mΞ) :
    Weight (joint ℱ 𝒢) t (fun x => H x.1) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.past.comp (show Measurable[(ℱ t).prod (𝒢 t),ℱ t] Prod.fst from
    @measurable_fst Ω Ξ (ℱ t) (𝒢 t)),C,fun x => hC x.1⟩

theorem Weight.snd {J : Ξ → ℂ} (h : Weight 𝒢 t J) (ℱ : Filtration ℝ mΩ) :
    Weight (joint ℱ 𝒢) t (fun x => J x.2) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.past.comp (@measurable_snd Ω Ξ (ℱ t) (𝒢 t)),C,fun x => hC x.2⟩

theorem Weight.section_left (h : Weight (joint ℱ 𝒢) s K) (y : Ξ) :
    Weight ℱ s (fun x => K (x,y)) := by
  obtain ⟨C,hC⟩ := h.bound
  have hi : Measurable[ℱ s,(ℱ s).prod (𝒢 s)] (fun x => (x,y)) := by
    letI := ℱ s
    letI := 𝒢 s
    exact measurable_id.prodMk measurable_const
  exact ⟨h.past.comp hi,C,fun x => hC _⟩

theorem Weight.section_right (h : Weight (joint ℱ 𝒢) s K) (x : Ω) :
    Weight 𝒢 s (fun y => K (x,y)) := by
  obtain ⟨C,hC⟩ := h.bound
  have hi : Measurable[𝒢 s,(ℱ s).prod (𝒢 s)] (fun y => (x,y)) := by
    letI := ℱ s
    letI := 𝒢 s
    exact measurable_const.prodMk measurable_id
  exact ⟨h.past.comp hi,C,fun y => hC _⟩

end FengWangKac.Ito
