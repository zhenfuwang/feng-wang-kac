import FengWangKac.SharpLowerProjection
import FengWangKac.SharpLowerBlock

/-! # Quadratic moments on the diagonal and off the diagonal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}

structure FiniteEnergy (F : Configuration n → ℝ) : Prop where
  integrable : Integrable F
  nonneg : ∀ᵐ V, 0 ≤ F V
  energy : Integrable (fun V => FengWangKac.energy V * F V)

def cov (A : Velocity →L[ℝ] Velocity) (F : Configuration n → ℝ) (i j : Fin n) :=
  ∫ V, F V * ⟪A (V i),V j⟫_ℝ

theorem label_energy (V : Configuration n) (i : Fin n) : ‖V i‖ ^ 2 ≤ energy V := by
  rw [energy_eq]
  exact (Finset.single_le_sum (f := fun j => ‖V j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem FiniteEnergy.cov_integrable (h : FiniteEnergy F)
    (A : Velocity →L[ℝ] Velocity) (i j : Fin n) :
    Integrable (fun V => F V * ⟪A (V i),V j⟫_ℝ) := by
  refine (h.energy.const_mul ‖A‖).mono'
    (h.integrable.aestronglyMeasurable.mul (by fun_prop)) ?_
  filter_upwards [h.nonneg] with V hV
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hV,mul_comm (F V),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) hV
  refine (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [sq_nonneg (‖V i‖ - ‖V j‖),label_energy V i,label_energy V j]

theorem cov_diagonal_eq (he : ExchangeableDensity F)
    (A : Velocity →L[ℝ] Velocity) (i j : Fin n) :
    cov A F i i = cov A F j j := by
  simpa only [cov,diagonal,quad,Function.comp_apply,Equiv.swap_apply_left] using
    relabel_test he (Equiv.swap j i) (diagonal A j)

theorem cov_distinct_eq (he : ExchangeableDensity F)
    (A : Velocity →L[ℝ] Velocity) {i j u v : Fin n} (hij : i ≠ j) (huv : u ≠ v) :
    cov A F i j = cov A F u v := by
  obtain ⟨σ,hu,hv⟩ := pair_permutation huv hij
  simpa only [cov,Function.comp_apply,hu,hv] using
    relabel_test he σ (fun V => ⟪A (V u),V v⟫_ℝ)

theorem block_expansion (A : Velocity →L[ℝ] Velocity) (F : Configuration n → ℝ)
    (e : Fin k ↪ Fin n) (V : Configuration n) :
    F V * block A (V ∘ e) =
      (∑ i, ∑ j, F V * ⟪A (V (e i)),V (e j)⟫_ℝ) / k := by
  simp only [block,quad,map_sum,sum_inner,inner_sum,← mul_div_assoc,Finset.mul_sum,
    Function.comp_apply]
  rw [Finset.sum_comm]

theorem FiniteEnergy.block_integrable (h : FiniteEnergy F)
    (A : Velocity →L[ℝ] Velocity) (e : Fin k ↪ Fin n) :
    Integrable (fun V => F V * block A (V ∘ e)) := by
  simp_rw [block_expansion]
  exact (integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => h.cov_integrable A (e i) (e j)).div_const _

theorem FiniteEnergy.block_cov (h : FiniteEnergy F)
    (A : Velocity →L[ℝ] Velocity) (e : Fin k ↪ Fin n) :
    (∫ V, F V * block A (V ∘ e)) = (∑ i, ∑ j, cov A F (e i) (e j)) / k := by
  simp_rw [block_expansion]
  rw [integral_div,integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ fun j _ => h.cov_integrable A (e i) (e j))]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    integral_finset_sum _ fun j _ => h.cov_integrable A (e i) (e j)

end FengWangKac.Sharp.Lower
