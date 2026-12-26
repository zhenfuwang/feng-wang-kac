import FengWangKac.LandauMassFlux
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The source term in the divergence of the Coulomb drift

Polar integration cancels the inverse square against the radial Jacobian.
The fundamental theorem on each ray recovers the density at the center.
The constant is the area of the unit sphere in three dimensions.
-/

noncomputable section
open MeasureTheory Real Metric Set Filter
open scoped Topology

namespace FengWangKac

private abbrev VSpace := sphere (0 : Velocity) 1
private abbrev radialMeasure := Measure.volumeIoiPow 2

private theorem radial_integrable (F : ℝ → ℝ)
    (h : Integrable (fun r : Ioi (0 : ℝ) => F r) radialMeasure) :
    IntegrableOn (fun r => r ^ 2 * F r) (Ioi 0) := by
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  unfold radialMeasure Measure.volumeIoiPow at h
  rw [integrable_withDensity_iff_integrable_smul'] at h
  · refine h.congr ?_
    filter_upwards with r
    simp [ENNReal.toReal_ofReal (sq_nonneg _)]
  · fun_prop
  · simp

private theorem radial_integral (F : ℝ → ℝ) :
    (∫ r : Ioi (0 : ℝ), F r ∂radialMeasure) = ∫ r in Ioi 0, r ^ 2 * F r := by
  simp only [radialMeasure, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ 2) • F a,
    setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem sphere_mass :
    (volume : Measure Velocity).toSphere.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Measure.real,
    EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  ring

private theorem polar_integral_const (g : Velocity → ℝ) (hg : Integrable g)
    (c : ℝ) (hray : ∀ u : VSpace,
      IntegrableOn (fun r : ℝ => r ^ 2 * g (r • (u : Velocity))) (Ioi 0) →
      (∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • (u : Velocity))) = c) :
    ∫ z, g z = 4 * π * c := by
  let μ : Measure Velocity := volume
  let T := homeomorphUnitSphereProd Velocity
  let F : VSpace × Ioi (0 : ℝ) → ℝ := fun x => g (T.symm x)
  have hcomp : F ∘ T = fun z => g z.val := by
    ext z; simp [F]
  have hpres : MeasurePreserving T (μ.comap (↑)) (μ.toSphere.prod radialMeasure) := by
    simpa only [finrank_euclideanSpace_fin, T, radialMeasure] using
      μ.measurePreserving_homeomorphUnitSphereProd
  have hi : Integrable F (μ.toSphere.prod radialMeasure) := by
    rw [← hpres.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp]
    have hs : IntegrableOn g ({(0 : Velocity)}ᶜ) μ := hg.integrableOn
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hs
  have he : (∫ z, g z) = ∫ x, F x ∂μ.toSphere.prod radialMeasure := by
    rw [← hpres.integral_comp (Homeomorph.measurableEmbedding _) F]
    change (∫ z, g z) = ∫ z, (F ∘ T) z ∂μ.comap (↑)
    rw [hcomp, integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  rw [he, integral_prod F hi]
  have hm : ∀ᵐ u ∂μ.toSphere, (∫ r, F (u,r) ∂radialMeasure) = c := by
    filter_upwards [hi.prod_right_ae] with u hu
    let R (r : ℝ) := g (r • (u : Velocity))
    exact (radial_integral R).trans (hray u (radial_integrable R hu))
  rw [integral_congr_ae hm, integral_const, smul_eq_mul]
  exact congrArg (· * c) sphere_mass

variable {f : Velocity → ℝ} {a K : ℝ}

private theorem decay_ray (h : FluxWeight f K a) (hf : Continuous f)
    (v u : Velocity) (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => -f (v - r • u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => ‖v - r • u‖) atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [eventually_ge_atTop (t + ‖v‖)] with r hr
    have hd := (abs_le.mp (abs_norm_sub_norm_le v (r • u))).1
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hd
    linarith only [hd, le_abs_self r,hr]
  have hlim := (tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop h.pos ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht))).const_mul K
  rw [mul_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) hlim
  rw [norm_neg]
  have hb := h.pointwise_bound hf (v-r • u)
  simp only [Function.comp_def, neg_mul] at hb ⊢
  exact (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (bracket_ge_one (v-r • u)))).trans hb

/-- Distributional divergence of the inverse-square radial field tested
against a translated density. The derivative is taken on the density. -/
theorem FluxWeight.coulomb_radial_integral (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) (v : Velocity)
    (hi : Integrable (fun z : Velocity => fderiv ℝ f (v-z) z / ‖z‖ ^ 3)) :
    (∫ z, fderiv ℝ f (v-z) z / ‖z‖ ^ 3) = 4 * π * f v := by
  refine polar_integral_const _ hi (f v) ?_
  intro u hu
  have hn : ‖(u : Velocity)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using u.property
  have he : EqOn (fun r : ℝ => r ^ 2 * (fderiv ℝ f (v-r • (u : Velocity)) (r • (u : Velocity)) /
      ‖r • (u : Velocity)‖ ^ 3)) (fun r => fderiv ℝ f (v-r • (u : Velocity)) u) (Ioi 0) := by
    intro r hr
    have hr' := mem_Ioi.mp hr
    dsimp only
    rw [map_smul, smul_eq_mul, norm_smul, hn, mul_one, Real.norm_of_nonneg hr'.le]
    field_simp
  have hi' := hu.congr_fun he measurableSet_Ioi
  have hder (r : ℝ) : HasDerivAt (fun t : ℝ => -f (v-t • (u : Velocity)))
      (fderiv ℝ f (v-r • (u : Velocity)) u) r := by
    have ht := ((hasDerivAt_id' r).smul_const (u : Velocity)).const_sub v
    simpa only [one_smul, map_neg, neg_neg, Function.comp_def] using
      ((hd _).hasFDerivAt.comp_hasDerivAt r ht).neg
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hder r) hi' (decay_ray h hd.continuous v u hn)]
  simp

end FengWangKac
