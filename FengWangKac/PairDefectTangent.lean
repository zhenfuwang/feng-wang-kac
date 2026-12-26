import FengWangKac.FisherPairBasic

/-!
# Integrating a flux tangent to the spheres about one point

A radial cutoff removes the possible singularity at the center. Its
gradient does not contribute to the divergence. Integrable first
derivatives off the center suffice, even on the initial time slice.
-/

noncomputable section
open MeasureTheory Real Set Metric Filter InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac.PairDefect

/-- The divergence of a tangential vector field has no point mass at y. -/
structure Tangent (y : Velocity) (X : Velocity → Velocity) : Prop where
  diff : ∀ x, y ≠ x → DifferentiableAt ℝ X x
  field : Integrable X
  derivative : Integrable (fun x => ‖fderiv ℝ X x‖)
  tangent : ∀ x, ⟪x-y,X x⟫_ℝ = 0

namespace Tangent

variable {X : Velocity → Velocity} {y : Velocity}

theorem smul (h : Tangent y X) {χ : Velocity → ℝ} (hd : Differentiable ℝ χ)
    (hb : ∀ x, ‖χ x‖ ≤ 1) {B : ℝ} (hc : ∀ x, ‖fderiv ℝ χ x‖ ≤ B) :
    Tangent y (fun x => χ x • X x) := by
  refine ⟨fun x hx => (hd x).smul (h.diff x hx),?_,?_,?_⟩
  · refine h.field.norm.mono'
      (hd.continuous.aestronglyMeasurable.smul h.field.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  · refine (h.derivative.add (h.field.norm.const_mul B)).mono'
      (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards [ae_velocity_ne y] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _),fderiv_fun_smul (hd x) (h.diff x hx)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hb x))
      (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _))
  · intro x
    rw [real_inner_smul_right,h.tangent,mul_zero]

theorem divergence_integrable (h : Tangent y X) : Integrable (velocityDivergence X) := by
  have hi : Integrable (fderiv ℝ X) :=
    (integrable_norm_iff (measurable_fderiv ℝ X).aestronglyMeasurable).mp h.derivative
  refine (FisherPair.trace.integrable_comp hi).congr ?_
  filter_upwards [ae_velocity_ne y] with x hx
  exact (FisherPair.divergence_trace (h.diff x hx)).symm

private def bump (n : ℕ) (y x : Velocity) :=
  smoothTransition (2 - ((n:ℝ)+1) * ‖x-y‖^2)

private theorem bump_smooth (n : ℕ) (y : Velocity) : ContDiff ℝ 1 (bump n y) :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

private theorem bump_compact (n : ℕ) (y : Velocity) : HasCompactSupport (bump n y) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y 2) ?_
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  by_contra! hz
  have he : 2 ≤ ((n:ℝ)+1) * ‖x-y‖^2 :=
    (by nlinarith : 2 ≤ ‖x-y‖^2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by simp))
  exact hx (smoothTransition.zero_of_nonpos (sub_nonpos.mpr he))

private theorem cutoff_diff (h : Tangent y X) (n : ℕ) :
    Differentiable ℝ (fun x => (1 - bump n y x) • X x) := by
  intro x
  by_cases hx : y = x
  · subst x
    have hc : Continuous (fun z : Velocity => ((n:ℝ)+1) * ‖z-y‖^2) := by fun_prop
    apply (differentiableAt_const (0:Velocity)).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually
      (Iio_mem_nhds (show ((n:ℝ)+1) * ‖y-y‖^2 < 1 by simp))] with z hz
    change ((n:ℝ)+1) * ‖z-y‖^2 < 1 at hz
    rw [bump,smoothTransition.one_of_one_le (by linarith only [hz]),sub_self,zero_smul]
  exact (((bump_smooth n y).differentiable le_rfl x).const_sub _).smul (h.diff x hx)

private theorem cutoff_orthogonal (h : Tangent y X) (n : ℕ) (x : Velocity) :
    ⟪gradient (fun z => 1 - bump n y z) x,X x⟫_ℝ = 0 := by
  let M := fun s : ℝ => 1 - smoothTransition (2 - ((n:ℝ)+1) * s)
  have hm : ContDiff ℝ 1 M := contDiff_const.sub (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have ht := (hasStrictFDerivAt_norm_sq (x-y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const y)
  have hd := (hm.differentiable le_rfl (‖x-y‖^2)).hasDerivAt.comp_hasFDerivAt x ht
  change HasFDerivAt (fun z => 1 - bump n y z) _ x at hd
  rw [gradient,toDual_symm_apply,hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,two_smul,ContinuousLinearMap.add_apply,
    innerSL_apply,h.tangent,add_zero,smul_zero]

private theorem cutoff_zero (h : Tangent y X) (n : ℕ) :
    (∫ x, (1 - bump n y x) * velocityDivergence X x) = 0 := by
  have hd := ((bump_smooth n y).differentiable le_rfl).const_sub 1
  obtain ⟨B,hB⟩ := ((bump_compact n y).fderiv ℝ).exists_bound_of_continuous
    ((bump_smooth n y).continuous_fderiv le_rfl)
  have hi := h.smul hd (fun x => by
    rw [bump,Real.norm_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
    exact sub_le_self _ (smoothTransition.nonneg _)) (B := B) (fun x => by
    simpa only [fderiv_const_sub,norm_neg] using hB x)
  obtain ⟨_,he⟩ := integral_velocityDivergence (h.cutoff_diff n) hi.field hi.derivative
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [ae_velocity_ne y] with x hx
  rw [velocityDivergence_smul (hd x) (h.diff x hx),h.cutoff_orthogonal,add_zero]

theorem divergence_zero (h : Tangent y X) : (∫ x, velocityDivergence X x) = 0 := by
  have hi := h.divergence_integrable
  have he : Tendsto (fun n => ∫ x, (1 - bump n y x) * velocityDivergence X x)
      atTop (𝓝 (∫ x, velocityDivergence X x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖velocityDivergence X x‖)
      (fun n => (continuous_const.sub (bump_smooth n y).continuous).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      filter_upwards with x
      rw [bump,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (smoothTransition.nonneg _))
    · filter_upwards [ae_velocity_ne y] with x hx
      have hv := sq_pos_of_pos (norm_sub_pos_iff.mpr hx.symm)
      have ht := tendsto_natCast_atTop_atTop.atTop_mul_const hv
      apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
      have h₂ : 2 ≤ ((n:ℝ)+1) * ‖x-y‖ ^ 2 := by
        rw [add_mul,one_mul]
        exact hn.trans (le_add_of_nonneg_right hv.le)
      rw [bump,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₂),sub_zero,one_mul]
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (h.cutoff_zero n).symm))

end Tangent
end FengWangKac.PairDefect
