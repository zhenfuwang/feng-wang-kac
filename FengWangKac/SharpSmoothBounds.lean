import FengWangKac.SharpSmoothComparison

/-!
# Uniform spatial estimates for the two smoothing errors

The polynomial order can be taken to be two for both errors. All
coefficients are fixed before the time slice and the smoothing radius.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {l L G H h : ℝ}

def vectorScale (l L G H : ℝ) := 30 * coeffScale l L G * localScale G H

def scalarScale (l L G H : ℝ) :=
  (18 * coeffScale l L G + 16 * π * L) * localScale G H

def rateScale (l L G H : ℝ) :=
  2 * linearScale l L G H + linearScale (lowerScale l L) (upperScale l L)
    (2 * G) (curvatureScale G H)

def comparisonScale (l L G H : ℝ) :=
  max 1 (max (4 * G) (max (vectorScale l L G H)
    (max (scalarScale l L G H) (rateScale l L G H))))

theorem comparisonScale_pos (l L G H : ℝ) : 0 < comparisonScale l L G H :=
  zero_lt_one.trans_le (le_max_left _ _)

namespace Slice

theorem vector_estimate (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    ‖fluxError h f v‖ ≤ vectorScale l L G H * h^2 * bracket v^2 * exp (4 * G * h * bracket v) := by
  have hp := (d.averaged hh hh').profile.pos v
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.norm_of_nonneg hp.le,← norm_smul,d.flux_error_eq hh hh',Real.norm_of_nonneg hp.le]
  refine (d.vector_error hh hh' v).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (d.error_le hh hh' v)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) d.coeffScale_nonneg)) (sq_nonneg h)).trans_eq ?_
  unfold vectorScale
  ring

theorem scalar_estimate (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    |scalarError h f v| ≤ scalarScale l L G H * h * bracket v^2 * exp (4 * G * h * bracket v) := by
  have hp := (d.averaged hh hh').profile.pos v
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,d.scalar_error_eq hh hh',abs_of_pos hp]
  refine (d.scalar_numerator hh hh' v).trans ?_
  have hC := d.coeffScale_nonneg
  have hL := d.upper
  have hD : 0 ≤ 18 * coeffScale l L G + 16 * π * L := by positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (d.error_le hh hh' v) hD) hh.le).trans_eq ?_
  unfold scalarScale
  ring

theorem uniform_errors (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    let C := comparisonScale l L G H
    ‖fluxError h f v‖ ≤ C * h^2 * bracket v^2 * exp (C * h * bracket v) ∧
    |scalarError h f v| ≤ C * min (bracket v) (h * bracket v^2 * exp (C * h * bracket v)) := by
  let C := comparisonScale l L G H
  have hc : 0 < C := comparisonScale_pos _ _ _ _
  have hx := bracket_pos v
  have hG : 4 * G ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hV : vectorScale l L G H ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hS : scalarScale l L G H ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hR : rateScale l L G H ≤ C :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hG hh.le) hx.le)
  dsimp only
  constructor
  · exact (d.vector_estimate hh hh' v).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (sq_nonneg _)) (sq_nonneg _))
      he (exp_pos _).le (by change 0 ≤ C * h^2 * bracket v^2; positivity))
  · rw [mul_min_of_nonneg _ _ hc.le]
    refine le_min ((d.scalar_error_linear hh hh' v).trans (mul_le_mul_of_nonneg_right hR hx.le)) ?_
    refine (d.scalar_estimate hh hh' v).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hS hh.le) (sq_nonneg (bracket v)))
      he (exp_pos _).le (by positivity)).trans_eq ?_
    unfold C
    ring

end Slice
end FengWangKac.Sharp
