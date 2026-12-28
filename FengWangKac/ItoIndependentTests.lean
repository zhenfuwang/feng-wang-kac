import FengWangKac.ItoBlockLinear

/-! # Combining independent continuous test systems in one family -/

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

variable {I J : Type*} {F : I → Pair Ω (EuclideanSpace ℝ ι)}
    {G : J → Pair Ξ (EuclideanSpace ℝ κ)}

theorem Tests.independent [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (h : Tests Q ℱ F) (g : Tests R 𝒢 G)
    (hc : ∀ i, ∀ᵐ x ∂Q, ContinuousOn (fun t => (F i).2 t x) (Ici 0))
    (hd : ∀ j, ∀ᵐ y ∂R, ContinuousOn (fun t => (G j).2 t y) (Ici 0)) :
    Tests (Q.prod R) (joint ℱ 𝒢) (fun z : I × J => Ito.combine (F z.1) (G z.2)) := by
  refine ⟨fun z => (h.sound z.1).combine (g.sound z.2) (hc _) (hd _),?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ c
  obtain ⟨a,ha⟩ := h.linear i k c
  obtain ⟨b,hb⟩ := g.linear j l c
  refine ⟨(a,b),?_⟩
  rw [← combine_linear]
  exact ha.combine hb

end FengWangKac.Ito
