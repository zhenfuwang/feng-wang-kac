import FengWangKac.SharpSmoothOscillation

/-!
# Four products in the commutator

Each product is compared with the product evaluated at the
mollified density. The matrix times the Hessian and the square
of the density are used in the divergence. The matrix times the
gradient and the drift times the density give the vector error.
-/

noncomputable section
open MeasureTheory Real Metric Set Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Sharp
open Higher Bernstein

variable {f : Velocity → ℝ} {l L h G H : ℝ} {v w : Velocity}

theorem smooth_combine {g : Velocity → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a h : ℝ) (v : Velocity) :
    smooth h (fun w => f w + a * g w) v = smooth h f v + a * smooth h g v := by
  unfold smooth
  rw [← integral_const_mul,← integral_add (smooth_integrable hf h v)
    ((smooth_integrable hg h v).const_mul a)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  ring

namespace Slice

theorem gradient_product (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (v : Velocity) (i j : Fin 3) :
    |smooth h (fun w => D (basis j) f w * matrix f i j w) v -
      D (basis j) (smooth h f) v * matrix (smooth h f) i j v| ≤
      2 * coeffScale l L G * localError f G H h v * h^2 := by
  have hc := smooth_covariance (d.matrix_cont i j) (d.direction j).continuous hh v
    (matrix f i j v) (D (basis j) f v) (mul_nonneg d.coeffScale_nonneg hh.le)
    (fun _ hy => d.matrix_near hh' i j hy) (fun _ hy => d.direction_oscillation hh hh' hy j)
  rw [d.matrix_smooth,← d.direction_smooth hh j] at hc
  have he : (fun w => D (basis j) f w * matrix f i j w) =
      fun w => matrix f i j w * D (basis j) f w := funext fun _ => mul_comm _ _
  rw [he,mul_comm (D _ _ v)]
  exact hc.trans_eq (by ring)

theorem drift_product (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (v : Velocity) (i : Fin 3) :
    |smooth h (fun w => f w * drift f i w) v -
      smooth h f v * drift (smooth h f) i v| ≤
      2 * coeffScale l L G * localError f G H h v * h^2 := by
  have hc := smooth_covariance (d.drift_cont i) d.diff.continuous hh v
    (drift f i v) (f v) (mul_nonneg d.coeffScale_nonneg hh.le)
    (fun _ hy => d.drift_near hh' i hy) (fun _ hy => d.oscillation hh hh' hy)
  rw [d.drift_smooth] at hc
  have he : (fun w => f w * drift f i w) =
      fun w => drift f i w * f w := funext fun _ => mul_comm _ _
  rw [he,mul_comm (smooth h f v)]
  exact hc.trans_eq (by ring)

theorem hessian_product (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (v : Velocity) (i j : Fin 3) :
    |smooth h (fun w => matrix f i j w * secondPartial f i j w) v -
      matrix (smooth h f) i j v * secondPartial (smooth h f) i j v| ≤
      2 * coeffScale l L G * localError f G H h v * h := by
  have hc := smooth_covariance (d.matrix_cont i j) (d.second_cont i j) hh v
    (matrix f i j v) 0 (mul_nonneg d.coeffScale_nonneg hh.le)
    (fun _ hy => d.matrix_near hh' i j hy)
    (B := localError f G H h v) (fun _ hy => by
      rw [sub_zero]; exact d.second_local hh hh' hy i j)
  rw [d.matrix_smooth,← d.second_smooth hh i j] at hc
  exact hc.trans_eq (by ring)

theorem density_product (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    |smooth h (fun w => f w ^ 2) v - smooth h f v ^ 2| ≤
      2 * L * localError f G H h v * h := by
  have hc := smooth_covariance d.diff.continuous d.diff.continuous hh v 0 (f v) d.upper.le
    (fun w _ => by rw [sub_zero,abs_of_pos (d.profile.pos w)]; exact d.density_ceiling w)
    (fun _ hy => d.oscillation hh hh' hy)
  simp only [sq]
  exact hc.trans_eq (by ring)

end Slice
end FengWangKac.Sharp
