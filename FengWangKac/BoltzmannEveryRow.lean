import FengWangKac.BoltzmannProductEnvelope
import FengWangKac.BoltzmannMeasureGibbs

/-! # Reduction to pointwise cancellation for multiplicatively bounded kernels -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}
open InformationTheory

structure MultKernel (μ : Measure α) (g : α → ℝ) (p A : ℝ) (H : α × α → ℝ) : Prop
    extends PowerWeight μ g p A where
  center : Centered μ H
  all_rows : ∀ x, (∫ y, H (x,y) ∂μ) = 0
  major : ProductBound H g

/-- A single exceptional set of velocities suffices for every sample size. -/
theorem Centered.every_row (hc : Centered μ H) (h : PowerWeight μ g p A) (hb : ProductBound H g) :
    ∃ K : α × α → ℝ, MultKernel μ g p A K ∧
      ∀ n, stat (n := n) n H =ᵐ[law μ n] stat n K := by
  obtain ⟨T,hT,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc.row)
  let S := Tᶜ ×ˢ Tᶜ
  let K := S.indicator H
  have he : ∀ᵐ x ∂μ, x ∉ T := measure_eq_zero_iff_ae_notMem.mp h0
  have hz (x) : (∫ y, K (x,y) ∂μ) = 0 := by
    by_cases hx : x ∈ T
    · simp [K,S,hx]
    refine (integral_congr_ae (g := fun y => H (x,y)) ?_).trans (not_not.mp (mt (@hT x) hx))
    filter_upwards [he] with y hy
    exact Set.indicator_of_mem (show (x,y) ∈ S from ⟨hx,hy⟩) H
  have hs (x y) : K (x,y) = K (y,x) := by
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;>
      simp [K,S,hx,hy,hc.symmetry x y]
  have hk : ProductBound K g := by
    intro x y
    by_cases hz : (x,y) ∈ S
    · rw [show K (x,y) = _ from Set.indicator_of_mem hz H]
      exact hb _ _
    rw [show K (x,y) = 0 from Set.indicator_of_notMem hz H,abs_zero]
    exact mul_nonneg (h.nonneg x) (h.nonneg y)
  refine ⟨K,⟨h,⟨hc.measurable.indicator (hm.compl.prod hm.compl),hs,
    ae_of_all _ hz⟩,hz,hk⟩,fun n => ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i : Fin n =>
    (eval_law μ i).quasiMeasurePreserving.ae he)] with X hx
  have hv (i j : Fin n) : K (X i,X j) = H (X i,X j) :=
    Set.indicator_of_mem (show (X i,X j) ∈ S from ⟨hx i,hx j⟩) H
  simp only [stat,pairSum,pairs,hv]

end FengWangKac.Boltzmann.Sums
