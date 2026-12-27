import FengWangKac.SharpFirstCut
import FengWangKac.MomentNearTrace
import FengWangKac.MomentNearCutoff

/-!
# Integration by parts in the far field

Both cutoffs are radial about the observation point. Contracting their
derivatives against a Coulomb column gives zero, including on the
transition annuli. No derivative of the cutoff enters the estimate.
-/

noncomputable section
open Real MeasureTheory Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Cross
open First

variable {d : ℝ} {u : Velocity → ℝ}

def away (d : ℝ) (x : ℝ) := smoothTransition (x / d^2 - 1)
def far (d : ℝ) (v w : Velocity) := away d (‖v-w‖^2)

theorem away_smooth (d : ℝ) : ContDiff ℝ ∞ (away d) :=
  smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)

theorem far_mem (d : ℝ) (v w : Velocity) : far d v w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem far_zero (hd : 0 < d) {v w : Velocity} (hw : ‖v-w‖ ≤ d) : far d v w = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((div_le_one (sq_pos_of_pos hd)).mpr (pow_le_pow_left₀ (norm_nonneg _) hw _)))

theorem far_one (hd : 0 < d) {v w : Velocity} (hw : 2*d ≤ ‖v-w‖) : far d v w = 1 := by
  apply smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ (sq_pos_of_pos hd)]
  nlinarith only [pow_le_pow_left₀ (by positivity) hw 2,sq_nonneg d]

def radial (b : ℝ → ℝ) (v w : Velocity) := b (‖v-w‖^2)

theorem radial_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (v : Velocity) :
    ContDiff ℝ 1 (radial b v) :=
  hb.comp ((contDiff_const.sub contDiff_id).norm_sq ℝ)

theorem radial_zero {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (v w p : Velocity) :
    fderiv ℝ (radial b v) w (coulomb (v-w) p) = 0 := by
  have hx := (hasStrictFDerivAt_norm_sq (v-w)).hasFDerivAt.comp w
    ((hasFDerivAt_id w).const_sub v)
  have hh := (hb.differentiable le_rfl _).hasDerivAt.comp_hasFDerivAt w hx
  change HasFDerivAt (radial b v) _ w at hh
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,two_smul,
    ContinuousLinearMap.add_apply,map_neg,innerSL_apply,coulomb_orthogonal,neg_zero,
    add_zero,smul_zero]

theorem compact_far (hu : ContDiff ℝ 1 u) (d : ℝ) (v p : Velocity) (m : ℕ) :
    (∫ w, cut m (‖v-w‖^2) * (far d v w * (fderiv ℝ u w (coulomb (v-w) p) +
      2 * coulombScalar p (v-w) * u w))) = 0 := by
  let b := fun x => cut m x * away d x
  have hb : ContDiff ℝ 1 b := ((cut_smooth m).mul (away_smooth d)).of_le (by simp)
  have hc : HasCompactSupport (radial b v) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall v (√((m:ℝ)+1))) ?_
    intro w hw
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    by_contra! hh
    have he : cut m (‖v-w‖^2) = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh.le)
    exact hw (by simp [radial,b,he])
  have hs := radial_smooth hb v
  refine Eq.trans (integral_congr_ae ?_)
    (MomentGrowth.compact_trace (hs.mul hu) hc.mul_right v p)
  filter_upwards with w
  rw [fderiv_fun_mul (hs.differentiable le_rfl w) (hu.differentiable le_rfl w),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,radial_zero hb]
  simp only [smul_eq_mul,radial,b,far]
  ring

theorem far_ibp (hu : ContDiff ℝ 1 u) (d : ℝ) (v p : Velocity)
    (hi : Integrable (fun w => far d v w * (fderiv ℝ u w (coulomb (v-w) p) +
      2 * coulombScalar p (v-w) * u w))) :
    (∫ w, far d v w * (fderiv ℝ u w (coulomb (v-w) p) +
      2 * coulombScalar p (v-w) * u w)) = 0 := by
  let U := fun w => far d v w * (fderiv ℝ u w (coulomb (v-w) p) +
    2 * coulombScalar p (v-w) * u w)
  have ht : Tendsto (fun m => ∫ w, cut m (‖v-w‖^2) * U w) atTop (𝓝 (∫ w, U w)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => ‖U w‖) (fun m => ?_)
      hi.norm (fun m => ?_) ?_
    · have hm := radial_smooth ((cut_smooth m).of_le (by simp)) v
      exact hm.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards with w
      rw [norm_mul,Real.norm_of_nonneg (cut_mem _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (cut_mem _ _).2
    filter_upwards with w
    simpa using (cut_limit (‖v-w‖^2)).mul_const (U w)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun m => (compact_far hu d v p m).symm))

end FengWangKac.Sharp.Cross
