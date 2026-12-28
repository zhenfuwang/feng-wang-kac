import FengWangKac.ItoCompletion

/-! # Energy control of missing noise coordinates -/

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

def residual (F : ℝ × Ω → Fin n → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (i : ι) (w : ℝ × Ω) :=
  (x - (rowSpace (F w)).starProjection x) i

omit mΩ in
theorem residual_le (F : ℝ × Ω → Fin n → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (i : ι) (w : ℝ × Ω) :
    ‖residual F x i w‖ ≤ ‖x‖ := by
  apply (PiLp.norm_apply_le (x - (rowSpace (F w)).starProjection x) i).trans
  rw [← starProjection_orthogonal_val]
  exact norm_starProjection_apply_le _ _

theorem residual_measurable [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    (hf : ∀ k, Embedded ℱ S (leftBlock κ) (fun w => F w k))
    (x : EuclideanSpace ℝ ι) (i : ι) :
    Measurable[predictable ℱ] (residual F x i) := by
  have hm := (Embedded.row_projection h hf x).measurable
  letI := predictable ℱ
  exact (PiLp.continuous_apply 2 _ i).measurable.comp (measurable_const.sub hm)

theorem residual_energy [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    (hf : ∀ k, Embedded ℱ S (leftBlock κ) (fun w => F w k))
    (x : EuclideanSpace ℝ ι) (i : ι) :
    FiniteEnergy Q (residual F x i) :=
  FiniteEnergy.bounded (measurable_of_predictable (residual_measurable h hf x i))
    (residual_le F x i)

end FengWangKac.Ito
