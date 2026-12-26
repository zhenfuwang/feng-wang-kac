import FengWangKac.SharpCommonCancellation
import FengWangKac.SharpCommonGrowth
import FengWangKac.SharpSmoothFlux

/-! # Pointwise bounds for all derivatives of the smoothed reference -/

noncomputable section
open Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein Bernstein

structure Datum (G H : ℝ) where
  f : Velocity → ℝ
  diff : Differentiable ℝ f
  pos : ∀ v, 0 < f v
  flux : FluxBounds f G H
  h : ℝ
  small : 0 < h
  large : h ≤ 1

namespace Datum
variable {G H : ℝ} (d : Datum G H)

def ref := Sharp.smooth d.h d.f

theorem positive (v : Velocity) : 0 < d.ref v :=
  (div_pos (d.pos v) (shiftFactor_pos _ _ _)).trans_le
    (smooth_near d.diff d.pos d.flux d.small d.large v).1

theorem smooth : ContDiff ℝ ∞ d.ref := smooth_contDiff d.diff.continuous d.small

theorem first_le (i : Fin 3) (v : Velocity) :
    |partialD [i] d.ref v / d.ref v| ≤ 2 * G * bracket v := by
  rw [abs_div,abs_of_pos (d.positive v),div_le_iff₀ (d.positive v),mul_comm _ (d.ref v)]
  rw [cons,nil,← gradient_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_basis,mul_one]
  exact smooth_gradient_le d.diff d.pos d.flux d.small d.large v

theorem curvature (v : Velocity) :
    curvatureMajorant d.f G H d.h v ≤ d.ref v * (4 * (H + G^2) *
      exp ((2 + 4 * G) * bracket v)) := by
  have hG := d.flux.gradient_nonneg
  have hH := d.flux.hessian_nonneg
  have hh := d.small
  have hx := bracket_pos v
  have hf := shiftFactor_pos G d.h v
  have hr := d.positive v
  have hu : d.f v ≤ d.ref v * shiftFactor G d.h v :=
    (div_le_iff₀ hf).mp (smooth_near d.diff d.pos d.flux d.small d.large v).1
  have hv := (mul_le_mul_of_nonneg_left (ratio_majorant_le hG hH d.large v) hr.le)
  have he : exp (4 * G * d.h * bracket v) = shiftFactor G d.h v * shiftFactor G d.h v := by
    unfold shiftFactor
    rw [← exp_add]
    congr 1
    ring
  rw [ratioMajorant,he] at hv
  unfold curvatureMajorant
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
  refine le_trans ?_ (hv.trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu hf.le) (show 0 ≤ 4 * (H+G^2) * bracket v ^ 2
      by positivity)) (sq_nonneg d.h)).trans_eq ?_
  ring

theorem higher_le (I : Word) (hI : I ≠ []) (i : Fin 3) (v : Velocity) :
    d.h ^ ((I ++ [i]).length - 2) * |partialD (I ++ [i]) d.ref v / d.ref v| ≤
      (kernelNorm I * (4 * (H+G^2))) * exp ((2 + 4 * G) * bracket v) := by
  have hh := d.small
  have hr := d.positive v
  have hK := kernelNorm_nonneg I
  have hw := density_partial d.diff d.pos d.flux hh d.large hI i v
  rw [abs_div,abs_of_pos hr,← mul_div_assoc,div_le_iff₀ hr]
  have hs := mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (d.curvature v) hh.le) hK) (by positivity)))
    (show 0 ≤ d.h ^ ((I ++ [i]).length - 2) by positivity)
  refine hs.trans_eq ?_
  have he : d.h ^ ((I ++ [i]).length - 2) * d.h = d.h ^ I.length := by
    rw [← pow_succ]
    congr 1
    simp only [List.length_append,List.length_singleton]
    have hi := List.length_pos_of_ne_nil hI
    omega
  rw [inv_pow,← he]
  field_simp

end Datum
end FengWangKac.Sharp.Common
