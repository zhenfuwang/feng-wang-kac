import FengWangKac.FluxRewriteScore

/-!
# Testing the weak score against a singular collision flux

A smooth cutoff in the squared separation removes the collision set.
Its derivative is radial, so the extra divergence term vanishes by the
tangency of the Coulomb flux. The truncated identities therefore pass
to the limit by dominated convergence with no error near the diagonal.
-/

noncomputable section
open MeasureTheory Real Filter Finset
open scoped InnerProductSpace Topology

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}
  {P : Configuration N → Configuration N} {K G H : ℝ} {i j : Fin N}

/-- The pair field, considered as a function of the full configuration. -/
def particleFlux (f : Velocity → ℝ) (i j : Fin N) (V : Configuration N) :=
  collisionFlux f (V i) (V j)

theorem measurable_particleFlux (hg : Continuous (logGradient f)) (i j : Fin N) :
    Measurable (particleFlux f i j) := by
  have hz : Continuous (fun V : Configuration N => V i - V j) := by fun_prop
  have hu : Continuous (fun V : Configuration N => logGradient f (V i) - logGradient f (V j)) :=
    (hg.comp (continuous_apply i)).sub (hg.comp (continuous_apply j))
  exact hz.norm.measurable.inv.smul (hu.measurable.sub
    (((hz.inner (𝕜 := ℝ) hu).measurable.div (hz.norm.measurable.pow_const 2)).smul hz.measurable))

theorem contDiffAt_particleFlux (hg : ContDiff ℝ 1 (logGradient f))
    {V : Configuration N} (hv : V i ≠ V j) : ContDiffAt ℝ 1 (particleFlux f i j) V := by
  have hz : ContDiffAt ℝ 1 (fun W : Configuration N => W i - W j) V :=
    ((contDiff_apply ℝ Velocity i).sub (contDiff_apply ℝ Velocity j)).contDiffAt
  have hu := ((hg.comp (contDiff_apply ℝ Velocity i)).sub
    (hg.comp (contDiff_apply ℝ Velocity j))).contDiffAt (x := V)
  have hn := hz.norm ℝ (sub_ne_zero.mpr hv)
  have h₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
  exact (hn.inv h₀).smul (hu.sub (((hz.inner ℝ hu).div (hn.pow 2) (pow_ne_zero _ h₀)).smul hz))

theorem particleDivergence_particleFlux (f : Velocity → ℝ) (hij : i ≠ j)
    (V : Configuration N) :
    particleDivergence (particleFlux f i j) i V =
      velocityDivergence (fun v => collisionFlux f v (V j)) (V i) := by
  simp only [particleDivergence, particleGradient, particleFlux, Function.update_self,
    Function.update_of_ne hij.symm, velocityDivergence]

private def radialMask (n : ℕ) (r : ℝ) := smoothTransition (n * r - 1)

private theorem radialMask_smooth (n : ℕ) : ContDiff ℝ 1 (radialMask n) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem masked_contDiff (hg : ContDiff ℝ 1 (logGradient f)) (i j : Fin N) (n : ℕ) :
    ContDiff ℝ 1 (fun V => radialMask n (separationSq i j V) • particleFlux f i j V) := by
  apply contDiff_iff_contDiffAt.mpr
  intro V
  by_cases hv : V i = V j
  · apply (contDiffAt_const (c := (0 : Velocity))).congr_of_eventuallyEq
    have hc : Continuous (fun W => (n : ℝ) * separationSq i j W) :=
      continuous_const.mul (contDiff_separationSq i j).continuous
    have ht : (n : ℝ) * separationSq i j V < 1 := by simp [separationSq, hv]
    filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds ht)] with W hw
    exact (congrArg (fun a : ℝ => a • particleFlux f i j W)
      (smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw.le))).trans (zero_smul _ _)
  · exact ((radialMask_smooth n).comp ((contDiff_separationSq i j).of_le (by simp))).contDiffAt.smul
      (contDiffAt_particleFlux hg hv)

private theorem radialMask_tendsto (hij : i ≠ j) {g : Configuration N → ℝ} (hi : Integrable g) :
    Tendsto (fun n => ∫ V, radialMask n (separationSq i j V) * g V) atTop (𝓝 (∫ V, g V)) := by
  refine tendsto_integral_of_dominated_convergence (fun V => ‖g V‖) ?_ hi.norm ?_ ?_
  · exact fun n => (((radialMask_smooth n).continuous.comp
      (contDiff_separationSq i j).continuous).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  · intro n
    filter_upwards with V
    rw [norm_mul, radialMask, Real.norm_of_nonneg (smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)
  · filter_upwards [ae_velocities_ne hij] with V hV
    have hv : 0 < separationSq i j V := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hV)) _
    have ht := tendsto_natCast_atTop_atTop.atTop_mul_const hv
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
    have he : 1 ≤ (n : ℝ) * separationSq i j V - 1 := by linarith
    rw [radialMask, smoothTransition.one_of_one_le he, one_mul]

namespace HasWeakRelativeScore

theorem integrable_collision (hp : HasWeakRelativeScore F f P)
    (hs : Function.support F ⊆ lowEnergy K N) (h : FluxBounds f G H) (i j : Fin N) :
    Integrable (fun V => ⟪P V i, collisionFlux f (V i) (V j)⟫_ℝ * F V) := by
  refine hp.integrable_pairing hs i
    (measurable_particleFlux h.diff.continuous i j).aestronglyMeasurable
    (C := (3 * G + 5 * H) * (K * N)) ?_
  intro V hV
  have hle : bracket (V j) ^ 2 ≤ K * N :=
    (single_le_sum (f := fun k => bracket (V k) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ j)).trans hV
  exact (h.flux_right _ _).trans (mul_le_mul_of_nonneg_left hle
    (by linarith [h.gradient_nonneg, h.hessian_nonneg]))

/-- The integration by parts identity for one directed pair. -/
theorem directed (hp : HasWeakRelativeScore F f P) (hs : Function.support F ⊆ lowEnergy K N)
    (hg : ContDiff ℝ 1 (logGradient f)) (h : FluxBounds f G H) (hij : i ≠ j)
    (hi : Integrable (fun V => directedDefect f (V i) (V j) * F V)) :
    (∫ V, directedDefect f (V i) (V j) * F V) =
      -(∫ V, ⟪P V i, collisionFlux f (V i) (V j)⟫_ℝ * F V) := by
  have hr := (radialMask_tendsto hij (hp.integrable_collision hs h i j)).neg
  refine tendsto_nhds_unique (radialMask_tendsto hij hi) (hr.congr' ?_)
  filter_upwards with n
  symm
  refine Eq.trans (integral_congr_ae ?_) ((hp.test hs i (masked_contDiff hg i j n)).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [ae_velocities_ne hij] with V hV
    rw [particleDivergence_separation hij ((radialMask_smooth n).differentiable le_rfl _)
      ((contDiffAt_particleFlux hg hV).differentiableAt le_rfl) (collisionFlux_orthogonal _ _ _),
      particleDivergence_particleFlux _ hij, real_inner_smul_left, directedDefect, particleFlux]
    ring
  · filter_upwards with V
    rw [real_inner_smul_right, particleFlux, mul_assoc]

end HasWeakRelativeScore
end FengWangKac
