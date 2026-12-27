import FengWangKac.BoltzmannWildSeries
import FengWangKac.BoltzmannWildDifferential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Regrouping the double gain expansion along the diagonals of the Wild series -/

noncomputable section
open Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a : ℕ → E} {C x r t L : ℝ}

open Finset

omit [NormedSpace ℝ E] in
theorem diagonal_tsum {G : ℕ × ℕ → E} (hs : Summable G) :
    (∑' i, ∑' j, G (i,j)) =
      ∑' n, ∑ i : Fin (n+1), G (i.val,n-i.val) := by
  rw [← hs.tsum_prod,← sigmaAntidiagonalEquivProd.tsum_eq G]
  have h := sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  refine h.tsum_sigma.trans ?_
  apply tsum_congr
  intro n
  rw [tsum_fintype,Fin.sum_univ_eq_sum_range (fun i => G (i,n-i)) (n+1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => G (i,j))]
  conv_rhs => rw [← Finset.sum_finset_coe]
  rfl

theorem wild_double {G : ℕ → ℕ → E} (hr : r ∈ Ico (0:ℝ) 1) (hG : ∀ i j, ‖G i j‖ ≤ C) :
    Summable (fun p : ℕ × ℕ => (wildCoeff r p.1 * wildCoeff r p.2) • G p.1 p.2) := by
  have h := (wildCoeff_sum hr).summable
  refine Summable.of_norm_bounded
    ((h.mul_of_nonneg h (wildCoeff_nonneg hr) (wildCoeff_nonneg hr)).mul_right C) ?_
  intro p
  have h0 := mul_nonneg (wildCoeff_nonneg hr p.1) (wildCoeff_nonneg hr p.2)
  rw [norm_smul,Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hG _ _) h0

theorem wild_convolution {G : ℕ → ℕ → E} (hr : r ∈ Ico (0:ℝ) 1)
    (hG : ∀ i j, ‖G i j‖ ≤ C)
    (hc : ∀ n : ℕ, ((n:ℝ)+1) • a (n+1) = ∑ i : Fin (n+1), G i.val (n-i.val)) :
    (∑' i, ∑' j, (wildCoeff r i * wildCoeff r j) • G i j) =
      (1-r)^2 • ∑' n : ℕ, (((n:ℝ)+1)*r^n) • a (n+1) := by
  rw [diagonal_tsum (wild_double hr hG),← tsum_const_smul'']
  refine tsum_congr fun n => ?_
  rw [mul_comm ((n:ℝ)+1),mul_smul,hc,smul_sum,smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul,wildCoeff,wildCoeff]
  congr 1
  calc
    _ = (1-r)^2 * (r^i.val * r^(n-i.val)) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

end FengWangKac.Boltzmann
