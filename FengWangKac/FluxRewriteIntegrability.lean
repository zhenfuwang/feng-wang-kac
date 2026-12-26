import FengWangKac.FluxRewrite
import FengWangKac.FluxRewriteHardy
import FengWangKac.FluxCutoff

/-!
# Integrability of the directed defect

On a bounded energy branch, the singularity of the flux divergence is
controlled by the first inverse power of the separation. The weak score
therefore suffices to justify every pair integral in Lemma 4.2.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}
  {P : Configuration N → Configuration N} {K G H : ℝ} {i j : Fin N}

private theorem measurable_flux_divergence (h : FluxBounds f G H) (hij : i ≠ j) :
    AEStronglyMeasurable (particleDivergence (particleFlux f i j) i) volume := by
  unfold particleDivergence
  refine Finset.aestronglyMeasurable_fun_sum _ ?_
  intro k _
  let g := fun V : Configuration N => particleFlux f i j V k
  let x := injectionAt i (EuclideanSpace.single k 1)
  have hc : Continuous (fun d : Configuration N →L[ℝ] ℝ => d x) :=
    continuous_id.clm_apply continuous_const
  refine (hc.measurable.comp (measurable_fderiv ℝ g)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_velocities_ne hij] with V hV
  have hd : DifferentiableAt ℝ (particleFlux f i j) V :=
    (h.differentiableAt_pair hV).comp V (f := fun W : Configuration N => (W i, W j))
      (by fun_prop)
  have hg : DifferentiableAt ℝ g V :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp V hd
  exact (particleGradient_apply hg i k).symm

private theorem bracket_lowEnergy {V : Configuration N} (hV : V ∈ lowEnergy K N) (i : Fin N) :
    bracket (V i) ^ 2 ≤ K * N :=
  (single_le_sum (f := fun k => bracket (V k) ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans hV

namespace HasWeakRelativeScore

theorem integrable_directed (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (h : FluxBounds f G H) (hij : i ≠ j) :
    Integrable (fun V => directedDefect f (V i) (V j) * F V) := by
  simp only [directedDefect, add_mul, ← particleDivergence_particleFlux _ hij]
  have hH := h.hessian_nonneg
  have hG := h.gradient_nonneg
  apply Integrable.add
  · have hi := hp.inverse_separation hF hn hs h.diff.continuous hij
    refine (hi.norm.const_mul (3 * (30 * H * (K * N + K * N)))).mono'
      ((measurable_flux_divergence h hij).mul hF.aestronglyMeasurable) ?_
    filter_upwards [ae_velocities_ne hij] with V hv
    by_cases hzero : F V = 0
    · simp [hzero]
    have hV := hs hzero
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ‖V i - V j‖⁻¹),
      particleDivergence_particleFlux f hij, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (velocityDivergence_le (h.differentiableAt_flux hv)).trans ?_
    rw [mul_assoc (3 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
    refine (h.flux_derivative_le hv).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (bracket_lowEnergy hV i) (bracket_lowEnergy hV j)) (by positivity))
        (by positivity)
  · have hg : Continuous (fun V : Configuration N => logGradient f (V i)) :=
      h.diff.continuous.comp (continuous_apply i)
    have hi := integrable_mul_lowEnergy hF hs hg.norm
    have hc : Continuous (fun p : Velocity × Velocity => ⟪p.1, p.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    have hb := (measurable_particleFlux h.diff.continuous i j).prodMk hg.measurable
    refine (hi.norm.const_mul ((3 * G + 5 * H) * (K * N))).mono'
      ((hc.measurable.comp hb).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards with V
    by_cases hzero : F V = 0
    · simp [hzero]
    rw [norm_mul, norm_mul, norm_norm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right ((h.flux_right _ _).trans
      (mul_le_mul_of_nonneg_left (bracket_lowEnergy (hs hzero) j) (by positivity))) (norm_nonneg _)

/-- Lemma 4.2. The weak relative score and the support condition suffice
for all integrability assertions about the particle law. -/
theorem rewrite_defect (hp : HasWeakRelativeScore F f P)
    (hF : Integrable F) (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (hg : ContDiff ℝ 1 (logGradient f)) (h : FluxBounds f G H)
    (hJ : ContDiff ℝ 1 (meanFlux f)) :
    integratedDefect f F = integratedFluxDefect F P (collisionFlux f) (meanFlux f) :=
  hp.integratedDefect_eq hF hs hg h hJ (fun _ _ => hp.integrable_directed hF hn hs h)

end HasWeakRelativeScore
end FengWangKac
