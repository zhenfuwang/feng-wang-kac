import FengWangKac.SharpSmoothCommutation
import FengWangKac.SharpSmoothError
import FengWangKac.LandauNondivergence
import FengWangKac.HigherNorm

/-!
# The smoothed matrix and drift in coordinates

Each coordinate of the Landau flux and each term of its divergence
is a product. Both factors, including the differentiated density, are
averaged by the same convolution.
-/

noncomputable section
open MeasureTheory Real Metric Set Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Sharp
open Higher Bernstein

variable {f : Velocity → ℝ} {l L h G H : ℝ}

def matrix (f : Velocity → ℝ) (i j : Fin 3) (v : Velocity) :=
  landauBilinear f v (basis i) (basis j)

def drift (f : Velocity → ℝ) (i : Fin 3) (v : Velocity) := coulombMoment f v (basis i)

def coeffScale (l L G : ℝ) :=
  G * (L * exp (l / 3) / (l / 3)) * exp (2 * (l / 3)) * fluxEnvelopeMass ((2 * (l / 3))/2)

namespace Slice

theorem hess (d : Slice l L G H f) : LogCurvature f H :=
  ⟨d.flux.hessian_nonneg,d.flux.diff,d.flux.hessian⟩

theorem coeffScale_nonneg (d : Slice l L G H f) : 0 ≤ coeffScale l L G := by
  have hw := d.profile.fluxWeight d.lower d.upper
  exact mul_nonneg (mul_nonneg (mul_nonneg d.flux.gradient_nonneg hw.nonneg) (exp_pos _).le)
    (fluxEnvelopeMass_nonneg (half_pos hw.pos))

theorem matrix_near (d : Slice l L G H f) (hh' : h ≤ 1) (i j : Fin 3)
    {v w : Velocity} (hw : w ∈ closedBall v h) :
    |matrix f i j w - matrix f i j v| ≤ coeffScale l L G * h :=
  (matrix_kernel (norm_basis i) (norm_basis j)).local_control
    (d.profile.fluxWeight d.lower d.upper) d.diff d.profile.pos
    d.flux.gradient_nonneg d.flux.gradient hh' hw

theorem drift_near (d : Slice l L G H f) (hh' : h ≤ 1) (i : Fin 3)
    {v w : Velocity} (hw : w ∈ closedBall v h) :
    |drift f i w - drift f i v| ≤ coeffScale l L G * h :=
  (drift_kernel (norm_basis i)).local_control
    (d.profile.fluxWeight d.lower d.upper) d.diff d.profile.pos
    d.flux.gradient_nonneg d.flux.gradient hh' hw

theorem matrix_cont (d : Slice l L G H f) (i j : Fin 3) : Continuous (matrix f i j) :=
  ((d.profile.fluxWeight d.lower d.upper).bilinear_contDiff _ _).continuous

theorem drift_cont (d : Slice l L G H f) (i : Fin 3) : Continuous (drift f i) := by
  have hw := d.profile.fluxWeight d.lower d.upper
  apply Differentiable.continuous (𝕜 := ℝ)
  intro v
  exact (hw.moment_derivative_transfer d.diff (mul_nonneg d.flux.gradient_nonneg hw.nonneg)
    (hw.gaussian_derivative d.diff d.profile.pos d.flux.gradient_nonneg d.flux.gradient) v _).1

theorem direction (d : Slice l L G H f) (i : Fin 3) : ContDiff ℝ 1 (D (basis i) f) :=
  (d.regular.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const

theorem second_cont (d : Slice l L G H f) (i j : Fin 3) : Continuous (secondPartial f i j) :=
  ((d.direction j).continuous_fderiv le_rfl).clm_apply continuous_const

theorem matrix_smooth (d : Slice l L G H f) (h : ℝ) (i j : Fin 3) (v : Velocity) :
    smooth h (matrix f i j) v = matrix (smooth h f) i j v :=
  (matrix_kernel (norm_basis i) (norm_basis j)).commute d.lower d.upper d.profile d.diff.continuous h v

theorem drift_smooth (d : Slice l L G H f) (h : ℝ) (i : Fin 3) (v : Velocity) :
    smooth h (drift f i) v = drift (smooth h f) i v :=
  (drift_kernel (norm_basis i)).commute d.lower d.upper d.profile d.diff.continuous h v

theorem direction_smooth (d : Slice l L G H f) (hh : 0 < h) (i : Fin 3) :
    D (basis i) (smooth h f) = smooth h (D (basis i) f) :=
  funext fun v => smooth_derivative (d.regular.of_le (by simp)) hh v _

theorem second_smooth (d : Slice l L G H f) (hh : 0 < h) (i j : Fin 3) :
    secondPartial (smooth h f) i j = smooth h (secondPartial f i j) := by
  rw [secondPartial,d.direction_smooth hh]
  exact funext fun v => smooth_derivative (d.direction j) hh v _

theorem flux_coord (d : Slice l L G H f) (i : Fin 3) (v : Velocity) :
    ⟪basis i,landauMassFlux f v⟫_ℝ =
      ∑ j, D (basis j) f v * matrix f i j v + 2 * (f v * drift f i v) := by
  have hw := d.profile.fluxWeight d.lower d.upper
  exact d.hess.massFlux_component hw d.diff d.profile.pos
    (mul_nonneg d.flux.gradient_nonneg hw.nonneg)
    (hw.gaussian_derivative d.diff d.profile.pos d.flux.gradient_nonneg d.flux.gradient) v _

theorem rate_coord (d : Slice l L G H f) (v : Velocity) :
    velocityDivergence (landauMassFlux f) v =
      (∑ i, ∑ j, matrix f i j v * secondPartial f i j v) + 8 * π * f v ^ 2 := by
  have hw := d.profile.fluxWeight d.lower d.upper
  have hc : HasLandauCoefficient f v := fun p => hw.bilinear_integrable v p p
  obtain ⟨S,hS⟩ := exists_landau_frame (ae_of_all _ fun w => (d.profile.pos w).le) hc
  rw [d.hess.massFlux_divergence hw d.regular d.profile.pos
      (mul_nonneg d.flux.gradient_nonneg hw.nonneg)
      (hw.gaussian_derivative d.diff d.profile.pos d.flux.gradient_nonneg d.flux.gradient) v S hS,
    ← hc.contraction_eq d.regular hS]
  rfl

end Slice
end FengWangKac.Sharp
