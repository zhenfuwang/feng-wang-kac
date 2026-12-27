import FengWangKac.BoltzmannDimerTriangle

/-! # Differential inequality for the logarithm of the second moment series -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}

variable (D) (μ)

/-- Trace of a chain of length 2j+2 with the endpoints identified. -/
def cycle (j : ℕ) := ∫ x, D.chain μ (2*j+1) x x ∂μ

theorem cycle_nonneg (j : ℕ) : 0 ≤ D.cycle μ j :=
  integral_nonneg fun _ => D.chain_nonneg μ _ _ _

def pathRate (m : ℕ) (s : ℝ) :=
  ∑ j ∈ range (2*m+1), ((j:ℝ)+1) * (s^j * D.pathMass μ j)

def cycleRate (m : ℕ) (s : ℝ) :=
  ∑ j ∈ range m, s^(2*j+1) * D.cycle μ j

variable [IsProbabilityMeasure μ]

theorem cycle_square (j : ℕ) :
    D.cycle μ j = ∫ x, ∫ z, D.chain μ j z x * D.chain μ j z x ∂μ ∂μ := by
  simp_rw [cycle,two_mul,D.chain_inner μ]

theorem cycle_integral (m : ℕ) (s : ℝ) :
    (∫ x, D.even μ s m x x ∂μ) = D.cycleRate μ m s := by
  have ht (j : ℕ) : Test (fun x => D.chain μ (2*j+1) x x) :=
    (D.chain_test μ _).comp (measurable_id.prodMk measurable_id)
  unfold even
  rw [integral_finset_sum _ (fun j _ => ((ht j).integ μ).const_mul _)]
  simp_rw [integral_const_mul,cycleRate,cycle]

theorem diagonal_estimate (hN : 0 < N) (hs : 0 ≤ s) (m : ℕ) :
    (∫ x, D.seriesC μ s m x x ∂μ) ≤
      D.seriesA μ s m * (D.pathRate μ m s + (N:ℝ)⁻¹ * D.cycleRate μ m s) := by
  have ht := (D.seriesC_test μ s m).comp (measurable_id.prodMk measurable_id)
  have hp := ((D.path_test μ s m).mul (D.path_test μ s m)).integ μ
  have he := (((D.even_test μ s m).comp
    (measurable_id.prodMk measurable_id)).integ μ).const_mul (N:ℝ)⁻¹
  have hb : ∀ x, D.seriesC μ s m x x ≤ D.seriesA μ s m *
      (D.path μ s m x * D.path μ s m x + (N:ℝ)⁻¹ * D.even μ s m x x) :=
    fun x => (D.marked_bounds μ hN hs m).1 x x
  refine (integral_mono (ht.integ μ) ((hp.add'' he).const_mul _) hb).trans ?_
  rw [integral_const_mul,integral_add hp he,integral_const_mul]
  change D.seriesA μ s m * (_ + (N:ℝ)⁻¹ * (∫ x, D.even μ s m x x ∂μ)) ≤ _
  rw [D.cycle_integral μ]
  exact mul_le_mul_of_nonneg_left (add_le_add (D.path_square μ hs m) le_rfl)
    (D.seriesA_pos μ hs _).le

theorem log_derivative_bound (hN : 0 < N) (hs : 0 ≤ s) (m : ℕ) :
    (N * ∫ x, D.seriesC μ s m x x ∂μ) / D.seriesA μ s (m+1) ≤
      N * D.pathRate μ m s + D.cycleRate μ m s := by
  have hr : 0 ≤ D.pathRate μ m s + (N:ℝ)⁻¹ * D.cycleRate μ m s :=
    add_nonneg (sum_nonneg fun i _ => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg hs _) (D.pathMass_nonneg μ _)))
      (mul_nonneg (by positivity) (sum_nonneg fun j _ =>
        mul_nonneg (pow_nonneg hs _) (D.cycle_nonneg μ _)))
  rw [div_le_iff₀ (D.seriesA_pos μ hs _)]
  refine (mul_le_mul_of_nonneg_left ((D.diagonal_estimate μ hN hs m).trans
    (mul_le_mul_of_nonneg_right (D.seriesA_step μ hs m) hr)) (Nat.cast_nonneg N)).trans_eq ?_
  field_simp

end Dimer

end Matching

end FengWangKac.Boltzmann
