import FengWangKac.ItoOrthonormalField

/-! # Completing a finite system from independent auxiliary rows -/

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

theorem complete_from_rows [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    {I : Type*} [Fintype I] (F : ℝ × Ω → I → EuclideanSpace ℝ ι)
    (A : ℝ × Ω → Fin (Fintype.card ι) → EuclideanSpace ℝ κ)
    (hf : ∀ k, Embedded ℱ S (leftBlock κ) (fun w => F w k))
    (ha : ∀ k, Embedded ℱ S (rightBlock ι) (fun w => A w k))
    (hl : ∀ T, 0 ≤ T → ∀ᵐ w ∂window Q 0 T, LinearIndependent ℝ (A w)) :
    ∃ U : ι → ℝ × Ω → EuclideanSpace ℝ (ι ⊕ κ),
      (∀ i, Attained S (U i)) ∧ OrthonormalField Q U ∧
      ∀ w k, ∑ i, F w k i • U i w = leftBlock κ (F w k) := by
  let e := Fintype.equivFin ι
  let d := Fintype.equivFin I
  let B := fun w => gramSchmidtNormed ℝ (A w) ∘ e
  have hb (i : ι) : Embedded ℱ S (rightBlock ι) (fun w => B w i) :=
    Embedded.gram_unit h ha (e i)
  have hn (w) (i : ι) : ‖B w i‖ ≤ 1 := by
    by_cases hw : B w i = 0
    · simp [hw]
    exact (gramSchmidtNormed_unit_length' (f := A w) (n := e i) hw).le
  have ho (T) (ht : 0 ≤ T) : ∀ᵐ w ∂window Q 0 T, Orthonormal ℝ (B w) := by
    filter_upwards [hl T ht] with w hw
    exact (gramSchmidtNormed_orthonormal hw).comp _ e.injective
  obtain ⟨U,hu,hr,he⟩ := complete_fields (F := fun w => F w ∘ d.symm) h
    (fun k => hf (d.symm k)) hb hn ho
  refine ⟨U,hu,hr,fun w k => ?_⟩
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he w (d k)

end FengWangKac.Ito
