import FengWangKac.ItoSynthesis

/-! # An isometric completion fixing the primary row space -/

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
variable {n : ℕ} {S : Space Ω (EuclideanSpace ℝ (ι ⊕ κ))}
open InnerProductSpace Submodule

variable (F : Fin n → EuclideanSpace ℝ ι) (B : ι → EuclideanSpace ℝ κ)

/-- The primary projection is retained, while the missing orthogonal
directions are supplied by the independent auxiliary block. -/
def completion :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
  let P := (rowSpace F).starProjection.toLinearMap
  (leftBlock κ).toLinearMap.comp P +
    (rightBlock ι).toLinearMap.comp ((synthesis B).comp (LinearMap.id - P))

theorem completion_apply (x : EuclideanSpace ℝ ι) :
    completion F B x = block ((rowSpace F).starProjection x)
      (synthesis B (x - (rowSpace F).starProjection x)) := by
  rw [block_eq]
  rfl

theorem completion_inner (hb : Orthonormal ℝ B) (x y : EuclideanSpace ℝ ι) :
    ⟪completion F B x,completion F B y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [completion_apply,completion_apply,block_inner,synthesis_inner hb,projection_inner]

theorem completion_row (k : Fin n) :
    ∑ i, F k i • completion F B (EuclideanSpace.basisFun ι ℝ i) = leftBlock κ (F k) := by
  rw [expand_basis,completion_apply,row_fixed,sub_self,map_zero]
  rfl

end FengWangKac.Ito
