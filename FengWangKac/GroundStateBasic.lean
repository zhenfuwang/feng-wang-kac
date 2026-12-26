import FengWangKac.LandauEntropyFlux
import FengWangKac.BernsteinProduct

/-!
# Ground state transform for the Maxwellian

The square root of the density ratio has unit second moment under the
Maxwellian. Its Gaussian Dirichlet integral is one quarter of the
relative Fisher information.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace FengWangKac

def groundState (f : Velocity → ℝ) (v : Velocity) := √(f v / maxwellian v)

namespace GroundState

def deviation (g : Velocity → ℝ) (v : Velocity) := (g v - 1) ^ 2 * maxwellian v

def dirichlet (g : Velocity → ℝ) (v : Velocity) := ‖gradient g v‖ ^ 2 * maxwellian v

variable {f : Velocity → ℝ} {G l L : ℝ}

theorem maxwellian_integrable : Integrable maxwellian :=
  Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)

theorem maxwellian_smooth : ContDiff ℝ 1 maxwellian := by
  unfold maxwellian
  exact contDiff_const.mul (contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).exp

theorem maxwellian_gradient (v : Velocity) :
    gradient maxwellian v = maxwellian v • (-v) := by
  have hd := maxwellian_smooth.differentiable le_rfl
  have hr := logGradient_maxwellian_ratio hd maxwellian_pos v
  have he : (fun w => maxwellian w / maxwellian w) = fun _ => (1 : ℝ) :=
    funext fun w => div_self (maxwellian_pos w).ne'
  have hz : logGradient (fun _ => 1) v = 0 := by
    unfold logGradient logDensity gradient
    simp
  rw [he, hz] at hr
  rw [gradient_eq_density_smul_logGradient hd maxwellian_pos,
    eq_neg_of_add_eq_zero_left hr.symm]

theorem pos (hp : ∀ v, 0 < f v) (v : Velocity) : 0 < groundState f v :=
  Real.sqrt_pos.2 (div_pos (hp v) (maxwellian_pos v))

theorem smooth (hf : ContDiff ℝ 1 f) (hp : ∀ v, 0 < f v) :
    ContDiff ℝ 1 (groundState f) :=
  (hf.div maxwellian_smooth (fun v => (maxwellian_pos v).ne')).sqrt
    (fun v => (div_pos (hp v) (maxwellian_pos v)).ne')

theorem square (hp : ∀ v, 0 < f v) (v : Velocity) :
    groundState f v ^ 2 * maxwellian v = f v := by
  rw [groundState, Real.sq_sqrt (div_pos (hp v) (maxwellian_pos v)).le,
    div_mul_cancel₀ _ (maxwellian_pos v).ne']

theorem gradient_eq (hf : ContDiff ℝ 1 f) (hp : ∀ v, 0 < f v) (v : Velocity) :
    gradient (groundState f) v =
      (groundState f v / 2) • logGradient (fun x => f x / maxwellian x) v := by
  let r := fun x => f x / maxwellian x
  have h₁ : Differentiable ℝ (logDensity r) :=
    ((hf.div maxwellian_smooth (fun x => (maxwellian_pos x).ne')).log
      (fun x => (div_pos (hp x) (maxwellian_pos x)).ne')).differentiable le_rfl
  have he : logDensity (groundState f) = fun x => (1 / 2 : ℝ) * logDensity r x := by
    funext x
    rw [logDensity, groundState, log_sqrt (div_pos (hp x) (maxwellian_pos x)).le]
    unfold logDensity r
    ring
  rw [gradient_eq_density_smul_logGradient ((smooth hf hp).differentiable le_rfl) (pos hp)]
  simp only [logGradient, gradient, he, fderiv_const_mul (h₁ v), map_smulₛₗ,
    starRingEnd_apply, star_trivial, smul_smul, ← mul_div_assoc, mul_one, r]

theorem fisher_eq (hf : ContDiff ℝ 1 f) (hp : ∀ v, 0 < f v) (v : Velocity) :
    dirichlet (groundState f) v =
      ‖logGradient (fun x => f x / maxwellian x) v‖ ^ 2 * f v / 4 := by
  rw [dirichlet, gradient_eq hf hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
  calc
    _ = ‖logGradient (fun x => f x / maxwellian x) v‖ ^ 2 *
        (groundState f v ^ 2 * maxwellian v) / 4 := by ring
    _ = _ := by rw [square hp]

theorem fisher_integrable (hf : ContDiff ℝ 1 f) (hg : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) (hs : ∀ v, ‖logGradient f v‖ ≤ G * bracket v) :
    Integrable (fun v => ‖logGradient (fun x => f x / maxwellian x) v‖ ^ 2 * f v) := by
  have hd := hf.differentiable le_rfl
  have hscore : Continuous (logGradient f) := by
    have he : ContDiff ℝ 1 (logDensity f) := hf.log fun x => (hg.pos x).ne'
    exact (toDual ℝ Velocity).symm.continuous.comp (he.continuous_fderiv le_rfl)
  simp_rw [logGradient_maxwellian_ratio hd hg.pos]
  refine ((hg.exponentialEnergy hl hL).second_moment.1.const_mul ((G + 1) ^ 2)).mono'
    (((hscore.add continuous_id).norm.pow 2).mul hf.continuous).aestronglyMeasurable ?_
  filter_upwards with v
  have hz : ‖logGradient f v + v‖ ≤ (G + 1) * bracket v := by
    rw [add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (hs v) (norm_le_bracket v))
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg.pos v).le), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (hg.pos v).le

theorem dirichlet_nonneg (g : Velocity → ℝ) (v : Velocity) : 0 ≤ dirichlet g v :=
  mul_nonneg (sq_nonneg _) (maxwellian_pos v).le

theorem deviation_nonneg (g : Velocity → ℝ) (v : Velocity) : 0 ≤ deviation g v :=
  mul_nonneg (sq_nonneg _) (maxwellian_pos v).le

end GroundState
end FengWangKac
