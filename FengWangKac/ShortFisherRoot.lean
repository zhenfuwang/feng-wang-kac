import FengWangKac.LocalLandauBasic
import FengWangKac.MovingLog
import FengWangKac.MomentGrowthGaussian

/-!
# The square root of a Landau density

Testing with the derivative of the square root gives an entropy
production weighted by the square root itself. A Gaussian upper bound
makes this weight strong enough to absorb the degeneracy at infinity.
The derivative bounds here only justify differentiation and integration
by parts. They will not enter the final estimate.
-/

noncomputable section

open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ShortFisher

variable {f : Velocity → ℝ} {A α K a G H : ℝ}

def root (f : Velocity → ℝ) (v : Velocity) := √(f v)

def rate (f : Velocity → ℝ) (v : Velocity) :=
  root f v / 2 * meanDefect f v

def flux (f : Velocity → ℝ) (v : Velocity) := root f v • meanFlux f v

theorem root_pos (hp : ∀ v, 0 < f v) (v) : 0 < root f v := Real.sqrt_pos.2 (hp v)

theorem root_upper (hA : 0 < A) (hu : ∀ v, f v ≤ A * exp (-α * ‖v‖ ^ 2)) (v : Velocity) :
    root f v ≤ √A * exp (-(α/2) * ‖v‖^2) := by
  refine (sqrt_le_sqrt (hu v)).trans_eq ?_
  rw [Real.sqrt_mul hA.le, ← Real.exp_half]
  ring_nf

theorem root_weight (hc : Continuous f) (hA : 0 < A) (hα : 0 < α)
    (hu : ∀ v, f v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    FluxWeight (root f) (√A * exp (α/2/3) / (α/2/3)) (2 * (α/2/3)) :=
  MomentGrowth.weight_of_upper hc.sqrt (fun _ => sqrt_nonneg _) (Real.sqrt_pos.2 hA)
    (half_pos hα) (root_upper hA hu)

theorem root_integrable (hc : Continuous f) (hA : 0 < A) (hα : 0 < α)
    (hu : ∀ v, f v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    Integrable (root f) := by
  refine ((gaussian_integrable_velocity (half_pos hα)).const_mul (√A)).mono'
    hc.sqrt.aestronglyMeasurable ?_
  filter_upwards with v
  rw [root,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact root_upper hA hu v

theorem density_upper (hw : FluxWeight f K a) (hc : Continuous f) (v : Velocity) :
    f v ≤ K * exp (-a * ‖v‖^2) := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (bracket_ge_one v))).trans
    (hw.pointwise_bound hc v)

theorem root_diff (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) :
    Differentiable ℝ (root f) := hd.sqrt fun v => (hp v).ne'

theorem root_gradient (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) (v : Velocity) :
    gradient (root f) v = (root f v / 2) • logGradient f v := by
  have he : logDensity (root f) = fun w => (1/2:ℝ) * logDensity f w := by
    funext w
    rw [logDensity,root,Real.log_sqrt (hp w).le]
    unfold logDensity
    ring
  have h := gradient_eq_density_smul_logGradient (root_diff hd hp) (root_pos hp) v
  rw [h]
  have hl : Differentiable ℝ (logDensity f) := hd.log fun w => (hp w).ne'
  simp only [logGradient, gradient, he, fderiv_const_mul (hl v), map_smulₛₗ,
    starRingEnd_apply,star_trivial,smul_smul]
  rw [← mul_div_assoc,mul_one]

theorem flux_identity (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hw : FluxWeight f K a) (v : Velocity) :
    rate f v = velocityDivergence (flux f) v / 2 +
      root f v * ⟪logGradient f v,meanFlux f v⟫_ℝ / 4 := by
  have hj : Differentiable ℝ (meanFlux f) := hb.weightedFlux_diff hw
  unfold flux
  rw [rate,meanDefect,velocityDivergence_smul (root_diff hd hp v) (hj v),
    root_gradient hd hp, real_inner_smul_left,real_inner_comm (meanFlux f v)]
  ring

theorem rate_bound (hb : FluxBounds f G H) (hw : FluxWeight f K a)
    (hc : Continuous f) (hK : 0 < K) (v : Velocity) :
    ‖rate f v‖ ≤ entropyEnvelope (meanDefectScale G H K a) (√K) (a/2) v := by
  have hr : 0 ≤ root f v := sqrt_nonneg _
  rw [rate,norm_mul,Real.norm_of_nonneg (div_nonneg hr zero_le_two),Real.norm_eq_abs,entropyEnvelope,
    mul_comm (root f v / 2)]
  exact mul_le_mul (hb.meanDefect_bound hw v)
    ((half_le_self hr).trans (root_upper hK (density_upper hw hc) v)) (div_nonneg hr zero_le_two)
      ((abs_nonneg _).trans (hb.meanDefect_bound hw v))

theorem rate_derivative {u : ℝ → Velocity → ℝ} {t : ℝ} (he : LandauFluxEquationAt u t)
    (hp : ∀ v, 0 < u t v) (hd : Differentiable ℝ (u t))
    (hb : FluxBounds (u t) G H) (hw : FluxWeight (u t) K a) (v : Velocity) :
    HasDerivAt (fun s => root (u s) v) (rate (u t) v) t := by
  have hj : Differentiable ℝ (meanFlux (u t)) := hb.weightedFlux_diff hw
  have h := (he v).sqrt (hp v).ne'
  rw [meanDefect_divergence hd hp (hj v)] at h
  convert h using 1
  have hx := Real.sqrt_pos.2 (hp v)
  rw [rate,root]
  field_simp
  rw [Real.sq_sqrt (hp v).le,mul_comm]

end FengWangKac.ShortFisher
