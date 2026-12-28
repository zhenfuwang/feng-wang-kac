import FengWangKac.ItoCompleteField

/-! # Simultaneous attainment of an orthonormal field fixing the primary rows -/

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

def OrthonormalField {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Measure Ω) (U : α → ℝ × Ω → E) : Prop :=
  ∀ T, 0 ≤ T → ∀ᵐ w ∂window Q 0 T, Orthonormal ℝ (fun i => U i w)

theorem OrthonormalField.unit {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : α → ℝ × Ω → E} (h : OrthonormalField Q U) (i : α) : UnitField Q (U i) :=
  fun T ht => (h T ht).mono fun _ hw => hw.norm_eq_one i

theorem completed_orthonormal (F : Fin n → EuclideanSpace ℝ ι)
    {B : ι → EuclideanSpace ℝ κ} (hb : Orthonormal ℝ B) :
    Orthonormal ℝ (fun i => completion F B (EuclideanSpace.basisFun ι ℝ i)) := by
  classical
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [completion_inner F B hb]
  exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun ι ℝ).orthonormal i j

theorem complete_fields [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    {F : ℝ × Ω → Fin n → EuclideanSpace ℝ ι} {B : ℝ × Ω → ι → EuclideanSpace ℝ κ}
    (hf : ∀ k, Embedded ℱ S (leftBlock κ) (fun w => F w k))
    (hb : ∀ i, Embedded ℱ S (rightBlock ι) (fun w => B w i))
    (hn : ∀ w i, ‖B w i‖ ≤ 1)
    (ho : ∀ T, 0 ≤ T → ∀ᵐ w ∂window Q 0 T, Orthonormal ℝ (B w)) :
    ∃ U : ι → ℝ × Ω → EuclideanSpace ℝ (ι ⊕ κ),
      (∀ i, Attained S (U i)) ∧ OrthonormalField Q U ∧
      ∀ w k, ∑ i, F w k i • U i w = leftBlock κ (F w k) :=
  ⟨fun i w => completion (F w) (B w) (EuclideanSpace.basisFun ι ℝ i),
    fun i => completed_field h hf hb hn (EuclideanSpace.basisFun ι ℝ i),fun T ht => (ho T ht).mono
      fun w hw => completed_orthonormal (F w) hw,fun w k => completion_row (F w) (B w) k⟩

end FengWangKac.Ito
