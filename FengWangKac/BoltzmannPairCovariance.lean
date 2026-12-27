import FengWangKac.BoltzmannLinearVariance
import FengWangKac.BoltzmannPairs

/-! # Orthogonality of distinct unordered pairs under a product law -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

structure Centered (μ : Measure α) (H : α × α → ℝ) : Prop where
  measurable : Measurable H
  symmetry : ∀ x y, H (x,y) = H (y,x)
  row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0

variable {i j k l : Fin n}

theorem Centered.unique_label (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ))
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) :
    (∫ X, H (X i,X j) * H (X k,X l) ∂law μ n) = 0 := by
  have hp := (hi.comp_measurePreserving (pair_law hij μ)).integrable_mul
    (hi.comp_measurePreserving (pair_law hkl μ))
  have hm := (hc.measurable.comp (pair_law hij μ).measurable).mul
    (hc.measurable.comp (pair_law hkl μ).measurable)
  change Integrable (fun X => H (X i,X j) * H (X k,X l)) (law μ n) at hp
  rw [integral_refresh i hp hm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(eval_law μ j).quasiMeasurePreserving.ae hc.row] with X hX
  simp only [Function.update_self, Function.update_of_ne hij.symm,
    Function.update_of_ne hik.symm, Function.update_of_ne hil.symm]
  rw [integral_mul_const]
  simp_rw [fun z => hc.symmetry z (X j)]
  exact mul_eq_zero_of_left hX _

theorem Centered.pair_covariance (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ))
    (hij : i < j) (hkl : k < l) (hne : (i,j) ≠ (k,l)) :
    (∫ X, H (X i,X j) * H (X k,X l) ∂law μ n) = 0 := by
  have hh : i ≠ k ∨ j ≠ l := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  by_cases h : i ≠ k ∧ i ≠ l
  · exact hc.unique_label hi hij.ne hkl.ne h.1 h.2
  have hjk : j ≠ k := by omega
  have hjl : j ≠ l := by omega
  simp_rw [fun X : Fin n → α => hc.symmetry (X i) (X j)]
  exact hc.unique_label hi hij.ne' hkl.ne hjk hjl

end FengWangKac.Boltzmann.Sums
