import FengWangKac.FisherPairBasic
import FengWangKac.SpatialProfile

/-!
# Vanishing of the directed defect in its differentiated variable

Remove the collision point and infinity at the same time. Both cutoff
derivatives are radial, while the collision flux is tangential. The
divergence theorem on the annulus therefore gives a zero integral with
no boundary error.
-/

noncomputable section
open MeasureTheory Real Filter Set Metric InnerProductSpace
open scoped Topology InnerProductSpace

namespace FengWangKac.FisherPair

private def mask (n : ℕ) (s : ℝ) :=
  smoothTransition (2 - s / (n+1)) - smoothTransition (2 - (n+1) * s)

private def annulus (n : ℕ) (y x : Velocity) := mask n (‖x-y‖ ^ 2)

private theorem mask_smooth (n : ℕ) : ContDiff ℝ 1 (mask n) := by
  have hs : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  exact (hs.comp (show ContDiff ℝ 1 (fun s : ℝ => 2 - s / (n+1)) from by fun_prop)).sub
    (hs.comp (show ContDiff ℝ 1 (fun s : ℝ => 2 - (n+1) * s) from by fun_prop))

private theorem annulus_smooth (n : ℕ) (y : Velocity) : ContDiff ℝ 1 (annulus n y) :=
  (mask_smooth n).comp (ContDiff.norm_sq (𝕜 := ℝ) (contDiff_id.sub contDiff_const))

private theorem annulus_near (n : ℕ) (y : Velocity) :
    ∀ᶠ x in 𝓝 y, annulus n y x = 0 := by
  have h₁ : Continuous (fun x : Velocity => ‖x-y‖ ^ 2 / (n+1)) := by fun_prop
  have h₂ : Continuous (fun x : Velocity => (n+1) * ‖x-y‖ ^ 2) := by fun_prop
  filter_upwards [h₁.continuousAt.eventually (Iio_mem_nhds (show ‖y-y‖ ^ 2 / (n+1) < 1 by simp)),
    h₂.continuousAt.eventually (Iio_mem_nhds (show (n+1) * ‖y-y‖ ^ 2 < 1 by simp))] with x hx hy
  change ‖x-y‖ ^ 2 / (n+1) < 1 at hx
  change (n+1) * ‖x-y‖ ^ 2 < 1 at hy
  rw [annulus, mask, smoothTransition.one_of_one_le (by linarith only [hx]),
    smoothTransition.one_of_one_le (by linarith only [hy]), sub_self]

private theorem annulus_compact (n : ℕ) (y : Velocity) :
    HasCompactSupport (annulus n y) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall y (2*((n:ℝ)+1))) ?_
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  by_contra! ht
  have h : (1:ℝ) ≤ n+1 := by simp
  have h₁ : 2 * ((n:ℝ)+1) ≤ ‖x-y‖ ^ 2 := by nlinarith
  have h₂ : 2 ≤ ((n:ℝ)+1) * ‖x-y‖ ^ 2 :=
    (by linarith : 2 ≤ ‖x-y‖ ^ 2).trans (le_mul_of_one_le_left (sq_nonneg _) h)
  apply hx
  rw [annulus, mask, smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr h₁)),
    smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₂), sub_zero]

private theorem annulus_tangent (n : ℕ) (f : Velocity → ℝ) (x y : Velocity) :
    ⟪gradient (annulus n y) x, collisionFlux f x y⟫_ℝ = 0 := by
  have ht := (hasStrictFDerivAt_norm_sq (x-y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const y)
  have hd := ((mask_smooth n).differentiable le_rfl (‖x-y‖^2)).hasDerivAt.comp_hasFDerivAt x ht
  change HasFDerivAt (annulus n y) _ x at hd
  rw [gradient, toDual_symm_apply, hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, two_smul, ContinuousLinearMap.add_apply,
    innerSL_apply, collisionFlux_orthogonal, add_zero, smul_zero]

private theorem annulus_limit (y : Velocity) {g : Velocity → ℝ} (hi : Integrable g) :
    Tendsto (fun n => ∫ x, annulus n y x * g x) atTop (𝓝 (∫ x, g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => (annulus_smooth n y).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    hi.norm ?_ ?_
  · intro n
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs (annulus n y x)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (smoothTransition.nonneg _)).trans
      (smoothTransition.le_one _), (sub_le_self _ (smoothTransition.nonneg _)).trans
      (smoothTransition.le_one _)⟩
  · filter_upwards [ae_velocity_ne y] with x hne
    have hv : 0 < ‖x-y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) _
    have ht := tendsto_natCast_atTop_atTop.atTop_mul_const hv
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop 2),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖x-y‖^2))] with n hn hm
    have h₁ : ‖x-y‖ ^ 2 / (n+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (hm.trans (le_add_of_nonneg_right zero_le_one))
    have h₂ : 2 ≤ ((n:ℝ)+1) * ‖x-y‖ ^ 2 := by
      rw [add_mul,one_mul]
      exact hn.trans (le_add_of_nonneg_right hv.le)
    rw [annulus, mask, smoothTransition.one_of_one_le (by linarith only [h₁]),
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₂), sub_zero, one_mul]

variable {f : Velocity → ℝ} {G H : ℝ}

private theorem smooth_truncation (hc : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 (logGradient f)) (n : ℕ) (y : Velocity) :
    ContDiff ℝ 1 (fun x => annulus n y x • (f x • collisionFlux f x y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = y
  · subst x
    apply (contDiffAt_const (c := (0 : Velocity))).congr_of_eventuallyEq
    filter_upwards [annulus_near n y] with x hx
    simp [hx]
  · have hz : ContDiffAt ℝ 1 (fun z => z-y) x := (contDiff_id.sub contDiff_const).contDiffAt
    have hu := (hg.sub (contDiff_const (c := logGradient f y))).contDiffAt (x := x)
    have hn := hz.norm ℝ (sub_ne_zero.mpr hx)
    have h₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    refine (annulus_smooth n y).contDiffAt.smul (hc.contDiffAt.smul ?_)
    exact (hn.inv h₀).smul
      (hu.sub (((hz.inner ℝ hu).div (hn.pow 2) (pow_ne_zero _ h₀)).smul hz))

/-- At fixed partner velocity, the singularity contributes no source
term to the integral of the directed divergence. -/
theorem directed_zero (hc : ContDiff ℝ (1+1) f) (hp : ∀ x, 0 < f x)
    (hf : FluxBounds f G H) (y : Velocity)
    (hi : Integrable (fun x => directedDefect f x y * f x)) :
    (∫ x, directedDefect f x y * f x) = 0 := by
  have hd := hc.differentiable (by simp)
  refine tendsto_nhds_unique (annulus_limit y hi) (tendsto_const_nhds.congr' ?_)
  filter_upwards with n
  let J := fun x => annulus n y x • (f x • collisionFlux f x y)
  have hs : ContDiff ℝ 1 J :=
    smooth_truncation (hc.of_le (by simp)) (contDiff_logGradient hp hc) n y
  have hk : HasCompactSupport J := (annulus_compact n y).smul_right
  obtain ⟨_,he⟩ := integral_velocityDivergence (hs.differentiable le_rfl)
    (hs.continuous.integrable_of_hasCompactSupport hk)
    ((hs.continuous_fderiv le_rfl).norm.integrable_of_hasCompactSupport (hk.fderiv ℝ).norm)
  refine he.symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_velocity_ne y] with x hx
  have ht := hf.differentiableAt_flux hx.symm
  have htm : DifferentiableAt ℝ (fun w => f w • collisionFlux f w y) x := (hd x).smul ht
  dsimp only [J]
  rw [velocityDivergence_smul ((annulus_smooth n y).differentiable le_rfl x)
      htm, velocityDivergence_smul (hd x) ht,
    real_inner_smul_right, annulus_tangent, gradient_eq_density_smul_logGradient hd hp,
    real_inner_smul_left, real_inner_comm, directedDefect]
  ring

end FengWangKac.FisherPair
