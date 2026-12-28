import FengWangKac.ItoBlockProcess

/-! # Compatibility of the phase identity with orthogonal independent sums -/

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

theorem Sound.combine [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (hp : Sound Q ℱ p) (hq : Sound R 𝒢 q)
    (hc : ∀ᵐ x ∂Q, ContinuousOn (fun t => p.2 t x) (Ici 0))
    (hd : ∀ᵐ y ∂R, ContinuousOn (fun t => q.2 t y) (Ici 0)) :
    Sound (Q.prod R) (joint ℱ 𝒢) (Ito.combine p q) := by
  refine ⟨hp.field.combine hq.field,hp.process.combine hq.process,?_⟩
  rw [combined_energy]
  exact hp.balance.independent_phase hq.balance hc hd

end FengWangKac.Ito
