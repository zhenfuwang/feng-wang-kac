import FengWangKac.BoltzmannSignSquare
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Exponential estimate for a bilinear form in two independent sign vectors -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

def rows (H : Fin n → Fin N → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (H i)

def squareSum (H : Fin n → Fin N → ℝ) := ∑ i, ∑ j, H i j ^ 2

def bilinear (H : Fin n → Fin N → ℝ) (x : Mask n) (y : Mask N) :=
  ∑ i, ∑ j, H i j * sign i x * sign j y

theorem squareSum_nonneg (H : Fin n → Fin N → ℝ) : 0 ≤ squareSum H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem rows_square (H : Fin n → Fin N → ℝ) :
    ∑ i, ‖rows H i‖^2 = squareSum H := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,rows,PiLp.toLp_apply,squareSum]

theorem partial_rows (H : Fin n → Fin N → ℝ) (x : Mask n) (I : Finset (Fin n)) (j : Fin N) :
    partialSum (rows H) I x j = ∑ i ∈ I, H i j * sign i x := by
  induction I using Finset.induction_on with
  | empty => simp [partialSum]
  | @insert i I hi ih =>
    have he : partialSum (rows H) (insert i I) x =
        term (rows H) i x + partialSum (rows H) I x := sum_insert hi
    rw [he,PiLp.add_apply,ih,sum_insert hi]
    by_cases h : i ∈ x <;> simp [term,sign,rows,h]

theorem bilinear_eq (H : Fin n → Fin N → ℝ) (x : Mask n) (y : Mask N) :
    bilinear H x y = ∑ j, sign j y * (partialSum (rows H) univ x j) := by
  unfold bilinear
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [partial_rows,mul_comm,sum_mul]

theorem sign_bilinear (H : Fin n → Fin N → ℝ) (he : 2*t^2*squareSum H ≤ 1) :
    avg (fun x => avg (fun y => exp (t * bilinear H x y))) ≤ exp (t^2*squareSum H) := by
  have hb (x : Mask n) : avg (fun y => exp (t * bilinear H x y)) ≤
      exp (t^2/2 * ‖partialSum (rows H) univ x‖^2) := by
    simp_rw [bilinear_eq,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact sign_linear_sum (fun j => partialSum (rows H) univ x j) univ t
  have hh : 4*(t^2/2)*(∑ i, ‖rows H i‖^2) ≤ 1 := by
    rw [rows_square]
    linarith only [he]
  refine (avg_mono hb).trans ((sign_square (rows H) univ (by positivity) hh).trans_eq ?_)
  rw [rows_square]
  ring_nf

end FengWangKac.Boltzmann.Sums
