import FengWangKac.ReferenceFloorFamily
import FengWangKac.SpatialProfile
import FengWangKac.LandauEntropyPair

/-!
# The angular family satisfies Assumption 1.2

The perturbation has compact support. The logarithmic derivatives are
therefore bounded on the perturbed region and agree with those of the
Maxwellian outside. The Gaussian upper parameter is independent of the
perturbation, while the two derivative constants may vary.
-/

noncomputable section

open MeasureTheory Real Metric Filter Set
open scoped ContDiff Topology

namespace FengWangKac.ReferenceFloor

variable {R ε : ℝ}

private theorem log_gradient_maxwellian : logGradient maxwellian = fun v => -v := by
  have h : ContDiff ℝ 1 maxwellian :=
    contDiff_const.mul (contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).exp
  have he : (fun v => maxwellian v / maxwellian v) = fun _ => (1:ℝ) :=
    funext fun v => div_self (maxwellian_pos v).ne'
  have hz : logGradient (fun _ => 1) = 0 := by
    funext v
    unfold logGradient logDensity gradient
    simp
  funext v
  have hv := logGradient_maxwellian_ratio (h.differentiable le_rfl) maxwellian_pos v
  rw [he,hz] at hv
  exact eq_neg_of_add_eq_zero_left hv.symm

theorem density_outside (hR : 0 < R) (ε : ℝ) {v : Velocity} (hv : 2*R < ‖v‖) :
    density R ε =ᶠ[𝓝 v] maxwellian := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hv)] with w hw
  have hw' : 2 * R ≤ bracket w := (le_of_lt hw).trans (norm_le_bracket w)
  simp only [density, perturb, fluxCutoff_zero hR hw', zero_mul, mul_zero, sub_zero, mul_one]

private theorem score_outside (hR : 0 < R) (ε : ℝ) {v : Velocity} (hv : 2*R < ‖v‖) :
    logGradient (density R ε) =ᶠ[𝓝 v] fun w => -w := by
  rw [← log_gradient_maxwellian]
  have he : logDensity (density R ε) =ᶠ[𝓝 v] logDensity maxwellian :=
    (density_outside hR ε hv).mono fun _ h => congrArg log h
  exact he.gradient

private theorem smooth_score (R : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ContDiff ℝ 1 (logGradient (density R ε)) :=
  contDiff_logGradient (density_pos R hε hε')
    ((density_smooth R ε).of_le (WithTop.coe_le_coe.mpr (le_top (a := (1 + 1 : ℕ∞)))))

private theorem score_bounds (hR : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ G > (0:ℝ), ∃ H > (0:ℝ), (∀ v, ‖logGradient (density R ε) v‖ ≤ G * bracket v) ∧
      ∀ v, ‖logHessian (density R ε) v‖ ≤ H * bracket v ^ 2 := by
  have hg := smooth_score R hε hε'
  have hc := isCompact_closedBall (0 : Velocity) (2*R)
  obtain ⟨G,hG⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuousOn (hg.continuous_fderiv le_rfl).continuousOn
  refine ⟨|G|+1,by positivity,|H|+1,by positivity,fun v => ?_,fun v => ?_⟩
  · by_cases hv : 2*R < ‖v‖
    · rw [(score_outside hR ε hv).eq_of_nhds, norm_neg]
      exact (norm_le_bracket v).trans (le_mul_of_one_le_left
        (bracket_pos _).le (by linarith [abs_nonneg G]))
    · have hv' : v ∈ closedBall (0 : Velocity) (2*R) := by
        rw [mem_closedBall,dist_zero_right]
        exact le_of_not_gt hv
      exact (hG _ hv').trans ((le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (bracket_ge_one v))))
  · have h : ‖logHessian (density R ε) v‖ ≤ |H|+1 := by
      by_cases hv : 2*R < ‖v‖
      · rw [logHessian, (score_outside hR ε hv).fderiv_eq]
        change ‖fderiv ℝ (-id : Velocity → Velocity) v‖ ≤ _
        rw [fderiv_neg, fderiv_id, norm_neg, ContinuousLinearMap.norm_id]
        exact le_add_of_nonneg_left (abs_nonneg _)
      · have hv' : v ∈ closedBall (0 : Velocity) (2*R) := by
          rw [mem_closedBall,dist_zero_right]
          exact le_of_not_gt hv
        exact (hH _ hv').trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bracket_ge_one v)))

private theorem integrable_entropy (hR : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1) :
    Integrable (fun v => density R ε v * log (density R ε v)) := by
  have hf := (density_smooth R ε).continuous
  let k := fun v => density R ε v * log (density R ε v) -
    maxwellian v * log (maxwellian v)
  have hk : Continuous k := (hf.mul (hf.log fun v => (density_pos R hε hε' v).ne')).sub
    (continuous_maxwellian.mul (continuous_maxwellian.log fun v => (maxwellian_pos v).ne'))
  have hs : HasCompactSupport k := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*R))
    intro v hv
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    exact hv (by simp only [k,(density_outside hR ε h).eq_of_nhds,sub_self])
  have hi : Integrable (fun v => maxwellian v * log (maxwellian v)) := by
    refine ((integrable_maxwellian.const_mul (-log maxwellianScale)).sub'
      (integrable_norm_sq_maxwellian.div_const 2)).congr ?_
    filter_upwards with v
    rw [log_maxwellian]
    ring
  exact ((hk.integrable_of_hasCompactSupport hs).add hi).congr
    (ae_of_all _ fun v => sub_add_cancel _ _)

theorem initial (hR : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ a : InitialBounds, a.L₀ = envelope ∧ InitialDensity a (density R ε) := by
  let f := density R ε
  obtain ⟨G,hG,H,hH,hg,hh⟩ := score_bounds hR hε hε'
  have hc := (density_smooth R ε).continuous
  have hp := density_pos R hε hε'
  have hs := smooth_score R hε hε'
  have hi : Integrable f :=
    Integrable.of_integral_ne_zero ((density_mass R ε).trans_ne one_ne_zero)
  have he : Integrable (fun v => ‖v‖^2 * f v) :=
    Integrable.of_integral_ne_zero ((density_energy R ε).trans_ne (by norm_num))
  let a : InitialBounds := ⟨∫ v, f v * log (f v),∫ v, ‖logGradient f v‖ ^ 2 * f v,
    envelope,G,H,envelope_pos,hG,hH⟩
  refine ⟨a,rfl,hc,fun v => (hp v).le,density_mass R ε,?_,density_momentum R ε,
    density_energy R ε,integrable_entropy hR hε hε',rfl,?_,rfl,density_gaussian R hε hε',
    ((density_smooth R ε).differentiable (by simp)).log (fun v => (hp v).ne'),
    hs.differentiable le_rfl,hg,hh⟩
  · refine (hi.add'' he).mono' (hc.smul continuous_id).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_smul,Real.norm_of_nonneg (hp v).le]
    change f v * ‖v‖ ≤ f v + ‖v‖^2 * f v
    have hx : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ f v from (hp v).le)]
  · refine ((hi.add'' he).const_mul (G^2)).mono'
      ((hs.continuous.norm.pow 2).mul hc).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp v).le)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg v) 2)
      (hp v).le).trans_eq ?_
    rw [mul_pow,bracket_sq]
    unfold f
    ring

/-- Even within the class of Assumption 1.2, fixing the Gaussian
upper parameter does not provide a common positive Gaussian lower bound. -/
theorem no_common_floor :
    ¬ ∃ c > (0:ℝ), ∃ C : ℝ, ∀ a : InitialBounds, a.L₀ = envelope →
      ∀ f : Velocity → ℝ, InitialDensity a f → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ f v := by
  rintro ⟨c,hc,C,h⟩
  let v : Velocity := EuclideanSpace.single 0 2
  let m := c * exp (-C * ‖v‖ ^ 2)
  have hm : 0 < m := by unfold m; positivity
  have hM := maxwellian_pos v
  let ε := min 1 (m / maxwellian v / 2)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨a,ha,hf⟩ := initial (R := 2+3) (by norm_num) hε (min_le_left _ _)
  have h₁ : m ≤ density (2+3) ε v := h a ha _ hf v
  have hp : plateau (2+3) v ≠ 0 := (plateau_axis (le_refl (2:ℝ))).trans_ne one_ne_zero
  rw [density_plateau _ _ _ hp] at h₁
  have h₂ : maxwellian v * ε ≤ m/2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq ?_
    field_simp
  linarith

end FengWangKac.ReferenceFloor
