import FengWangKac.SharpSmoothEntries
import FengWangKac.SharpSmoothCovariance

/-!
# Coordinate oscillation estimates and local error scale

On the same averaging ball use a common bound for the ordinary
Hessian and a Lipschitz bound for the density and its gradient.
The scale is proportional to the mollified density up to a linear
exponential correction.
-/

noncomputable section
open MeasureTheory Real Metric Set Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Sharp
open Higher Bernstein

variable {f : Velocity → ℝ} {l L h G H : ℝ} {v w : Velocity}

def localScale (G H : ℝ) := 2 * G + 4 * (H + G^2)

def localError (f : Velocity → ℝ) (G H h : ℝ) (v : Velocity) :=
  f v * shiftFactor G h v * (localScale G H * bracket v ^ 2)

namespace Slice

theorem scale_nonneg (d : Slice l L G H f) : 0 ≤ localScale G H :=
  add_nonneg (mul_nonneg zero_le_two d.flux.gradient_nonneg)
    (mul_nonneg (by norm_num) (add_nonneg d.flux.hessian_nonneg (sq_nonneg _)))

theorem error_nonneg (d : Slice l L G H f) (h : ℝ) (v : Velocity) :
    0 ≤ localError f G H h v :=
  mul_nonneg (mul_nonneg (d.profile.pos _).le (shiftFactor_pos _ _ _).le)
    (mul_nonneg d.scale_nonneg (sq_nonneg _))

theorem error_le (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    localError f G H h v ≤
      smooth h f v * (localScale G H * bracket v^2 * exp (4 * G * h * bracket v)) := by
  have h₁ := (smooth_near d.diff d.profile.pos d.flux hh hh' v).1
  have h₂ := (div_le_iff₀ (shiftFactor_pos _ _ _)).mp h₁
  have he : exp (4 * G * h * bracket v) = shiftFactor G h v * shiftFactor G h v := by
    rw [shiftFactor,← exp_add]
    congr 1
    ring
  unfold localError
  rw [he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
    (shiftFactor_pos _ _ _).le) (mul_nonneg d.scale_nonneg (sq_nonneg _))).trans_eq ?_
  ring

theorem curvature_le (d : Slice l L G H f) (h : ℝ) (v : Velocity) :
    curvatureMajorant f G H h v ≤ localError f G H h v := by
  unfold curvatureMajorant localError localScale
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg zero_le_two d.flux.gradient_nonneg)) (sq_nonneg _))
    (mul_nonneg (d.profile.pos _).le (shiftFactor_pos _ _ _).le)

theorem oscillation (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : w ∈ closedBall v h) : |f w - f v| ≤ localError f G H h v * h := by
  have hG := d.flux.gradient_nonneg
  have hH := d.flux.hessian_nonneg
  refine (density_near_gradient d.diff d.profile.pos d.flux hh hh' hw).trans ?_
  unfold localError localScale
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0:ℕ))) (bracket_pos _).le (by positivity))
      (mul_nonneg (d.profile.pos _).le (shiftFactor_pos _ _ _).le)) hh.le

theorem direction_oscillation (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : w ∈ closedBall v h) (i : Fin 3) :
    |D (basis i) f w - D (basis i) f v| ≤ localError f G H h v * h := by
  rw [← gradient_inner, ← gradient_inner,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_basis,mul_one]
  exact (gradient_near d.diff d.profile.pos d.flux hh hh' hw).trans
    (mul_le_mul_of_nonneg_right (d.curvature_le h v) hh.le)

theorem second_local (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : w ∈ closedBall v h) (i j : Fin 3) :
    |secondPartial f i j w| ≤ localError f G H h v := by
  have hH := d.flux.hessian_nonneg
  have hd := gradient_diff d.diff d.profile.pos d.flux
  have he : ⟪fderiv ℝ (gradient f) w (basis i),basis j⟫_ℝ = secondPartial f i j w := by
    simpa only [gradient_inner] using (D_inner_const (hd w) (basis i) (basis j)).symm
  rw [← he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_basis,mul_one]
  refine ((fderiv ℝ (gradient f) w).le_opNorm _).trans ?_
  rw [norm_basis,mul_one]
  refine (density_hessian d.diff d.profile.pos d.flux _).trans
    (le_trans ?_ (d.curvature_le h v))
  refine mul_le_mul (density_near d.diff d.profile.pos d.flux hh hh' hw).2 ?_
    (by positivity) (mul_nonneg (d.profile.pos _).le (shiftFactor_pos _ _ _).le)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos _).le
    (bracket_near hh' hw) 2) (by positivity : 0 ≤ H + G ^ 2)).trans_eq ?_
  ring

theorem density_ceiling (d : Slice l L G H f) (w : Velocity) : f w ≤ L :=
  ((d.profile.pointwise_bounds d.diff.continuous w).2).trans
    (mul_le_of_le_one_right d.upper.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.lower.le) (sq_nonneg _))))

end Slice
end FengWangKac.Sharp
