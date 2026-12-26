import FengWangKac.MomentNearBasic
import FengWangKac.MomentGrowthDerivatives

/-!
# Radial cancellation for the short-range cutoff

Every column of the Coulomb matrix is tangent to the sphere about
the fixed particle. Thus neither of the two integrations by parts
differentiates the radial cutoff in a nonzero direction.
-/

noncomputable section
open MeasureTheory Real Metric
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

theorem coulomb_swap (v w p : Velocity) : coulomb (v-w) p = coulomb (w-v) p := by
  rw [← neg_sub w v]
  simp only [coulomb,norm_neg,inner_neg_left,neg_div,neg_smul,smul_neg,neg_neg]

theorem coulomb_shift (v w : Velocity) : coulomb (v-w) v = coulomb (v-w) w := by
  obtain ⟨A,h⟩ := coulomb_linearMap_apply (v-w)
  rw [← h,← h,← sub_eq_zero,← map_sub,h,coulomb_radial]

def shifted (y x : Velocity) := fluxCutoff 2 (x-y)

theorem shifted_smooth (y : Velocity) : ContDiff ℝ 1 (shifted y) :=
  ((fluxCutoff_smooth 2).of_le (by simp)).comp (contDiff_id.sub contDiff_const)

theorem shifted_compact (y : Velocity) : HasCompactSupport (shifted y) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (2*2:ℝ)) ?_
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_le_bracket (x-y)).trans (le_of_not_gt fun h =>
    hx (fluxCutoff_zero (by norm_num : (0:ℝ) < 2) h.le))

private theorem radial_zero (z p : Velocity) :
    fderiv ℝ (fluxCutoff 2) z (coulomb z p) = 0 := by
  have hb : HasFDerivAt bracket ((1 / (2 * bracket z)) • (2 • innerSL ℝ z)) z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add (1:ℝ)).sqrt (by dsimp; positivity)
  have hs : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have h : DifferentiableAt ℝ (fun s : ℝ => smoothTransition (2 - s / 2)) (bracket z) :=
    (hs.comp (show ContDiff ℝ 1 (fun s : ℝ => 2 - s / 2) from by fun_prop)).differentiable le_rfl _
  have h₁ := h.hasDerivAt.comp_hasFDerivAt z hb
  change HasFDerivAt (fluxCutoff 2) _ z at h₁
  rw [h₁.fderiv]
  simp only [ContinuousLinearMap.smul_apply,two_smul,ContinuousLinearMap.add_apply,
    innerSL_apply,coulomb_orthogonal,add_zero,smul_zero]

theorem shifted_zero (y x p : Velocity) :
    fderiv ℝ (shifted y) x (coulomb (y-x) p) = 0 := by
  have hd := ((fluxCutoff_diff 2 (x-y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const y))
  change HasFDerivAt (shifted y) _ x at hd
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    coulomb_swap,radial_zero]

end FengWangKac.MomentGrowth
