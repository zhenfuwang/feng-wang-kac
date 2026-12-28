import FengWangKac.ItoResidual

/-! # Attainment of every completed noise direction -/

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

variable {F : ℝ × Ω → Fin n → EuclideanSpace ℝ ι}
  {B : ℝ × Ω → ι → EuclideanSpace ℝ κ}

theorem completed_field [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    (hf : ∀ k, Embedded ℱ S (leftBlock κ) (fun w => F w k))
    (hb : ∀ i, Embedded ℱ S (rightBlock ι) (fun w => B w i))
    (hn : ∀ w i, ‖B w i‖ ≤ 1) (x : EuclideanSpace ℝ ι) :
    Attained S (fun w => completion (F w) (B w) x) := by
  have he (i : ι) : Embedded ℱ S (rightBlock ι)
      (fun w => residual F x i w • B w i) := by
    refine (hb i).product h (residual_measurable h hf x i) ?_
    exact FiniteEnergy.bounded_product (measurable_of_predictable (hb i).measurable)
      (fun _ _ => ae_of_all _ fun w => hn w i) (residual_energy h hf x i)
  have hy := Embedded.sum Finset.univ (fun i _ => he i)
  simp_rw [completion_apply,block_eq]
  exact (Embedded.row_projection h hf x).attained.add hy.attained

end FengWangKac.Ito
