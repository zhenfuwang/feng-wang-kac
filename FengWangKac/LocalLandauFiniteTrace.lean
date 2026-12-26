import FengWangKac.LocalLandauFiniteKernel

/-!
# Weak Coulomb traces from the inverse-square bound

The compact test controls the outer integral in velocity. Hardy's
estimate controls the inner integral independently of the observation
point, with no need for an envelope at infinity.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.FiniteCeiling.Data
open WeakMass Bernstein

variable {f g : Velocity → ℝ} {I : ℝ}

theorem bilinear_variation (h : Data f I) (v p q r : Velocity) :
    Integrable (fun w => f w * coulombVariation p q (v-w) r) ∧
    fderiv ℝ (fun x => landauBilinear f x p q) v r =
      ∫ w, f w * coulombVariation p q (v-w) r := by
  have hi (p : Velocity) :
      Integrable (fun w => f w * fderiv ℝ (landauKernel p) (v-w) r) :=
    (h.landau_derivative_integrable v p).apply_continuousLinearMap r
  have hd (p) := (h.landau_hasFDerivAt v p).differentiableAt
  have he (w) : f w * coulombVariation p q (v-w) r =
      (f w * fderiv ℝ (landauKernel (p+q)) (v-w) r -
       f w * fderiv ℝ (landauKernel p) (v-w) r -
       f w * fderiv ℝ (landauKernel q) (v-w) r) / 2 := by
    rw [coulombVariation, ← mul_div_assoc, mul_sub, mul_sub]
  simp only [he]
  refine ⟨(((hi _).sub (hi _)).sub (hi _)).div_const 2, ?_⟩
  simp_rw [h.bilinear_polarization]
  rw [fderiv_polarization (hd _) (hd _) (hd _), integral_div]
  rw [integral_sub, integral_sub (hi (p+q)) (hi p)]
  · simp only [h.landau_fderiv_apply]
  · exact (hi (p+q)).sub (hi p)
  · exact hi q

theorem trace_landauBilinear (h : Data f I) (v q : Velocity) :
    (∑ i : Fin 3, fderiv ℝ (fun x => landauBilinear f x (EuclideanSpace.single i 1) q)
      v (EuclideanSpace.single i 1)) = -2 * coulombMoment f v q := by
  let e (i : Fin 3) : Velocity := EuclideanSpace.single i 1
  have he (i) := h.bilinear_variation v (e i) q (e i)
  change (∑ i, fderiv ℝ (fun x => landauBilinear f x (e i) q) v (e i)) = _
  simp_rw [fun i => (he i).2]
  rw [← integral_finset_sum _ (fun i _ => (he i).1), coulombMoment, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_velocity_ne v] with w hw
  unfold e
  rw [← Finset.mul_sum, coulombVariation_trace q (sub_ne_zero.mpr hw), coulombScalar]
  ring

theorem frameBilinear_eq (hw : Data f I) (v : Velocity)
    (σ : DiffusionFrame) (hσ : ∀ q, frameQuadratic σ q = landauQuadratic f v q)
    (p q : Velocity) : frameBilinear σ p q = landauBilinear f v p q := by
  simp only [frame_polarize, hσ, hw.bilinear_polarization]

private theorem scalar_bound (h : Data f I) (v p : Velocity) :
    ∀ᵐ w ∂volume, ‖coulombScalar p (v-w) * f w‖ ≤ ‖p‖ * ((‖w-v‖ ^ 2)⁻¹ * f w) := by
  filter_upwards [ae_velocity_ne v] with w hne
  have hn := norm_sub_pos_iff.mpr hne
  rw [norm_mul,coulombScalar,norm_div,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs, Real.norm_of_nonneg (h.nonneg w),norm_sub_rev w v]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (abs_real_inner_le_norm _ _) (by positivity)) (h.nonneg w)).trans_eq ?_
  field_simp

theorem moment_integrable (h : Data f I) (v p : Velocity) :
    Integrable (fun w => coulombScalar p (v-w) * f w) := by
  have hm : Measurable (fun w => coulombScalar p (v-w)) := by
    unfold coulombScalar
    fun_prop
  exact (((h.hardy v).1).const_mul ‖p‖).mono'
    (hm.aestronglyMeasurable.mul h.cont.aestronglyMeasurable) (h.scalar_bound v p)

theorem moment_bound (h : Data f I) (v p : Velocity) :
    ‖coulombMoment f v p‖ ≤ ‖p‖ * I := by
  obtain ⟨hi,hb⟩ := h.hardy v
  refine (norm_integral_le_of_norm_le (hi.const_mul _) (h.scalar_bound v p)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg p)

private def kernel (f g : Velocity → ℝ) (v w : Velocity) :=
  f w * (fderiv ℝ g v (w - v) / ‖w - v‖ ^ 3)

private theorem kernel_bound (hw : Data f I) (g : Velocity → ℝ) (v : Velocity) :
    ∀ᵐ w ∂volume, ‖kernel f g v w‖ ≤
      ‖fderiv ℝ g v‖ * ((‖w-v‖ ^ 2)⁻¹ * f w) := by
  filter_upwards [ae_velocity_ne v] with w hne
  have hd := norm_sub_pos_iff.mpr hne.symm
  rw [kernel,norm_mul,norm_div,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (hw.nonneg w)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((fderiv ℝ g v).le_opNorm _) (by positivity)) (hw.nonneg w)).trans_eq ?_
  field_simp

private theorem kernel_integrable (hw : Data f I) (hf : Continuous f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (Function.uncurry (kernel f g)) (volume.prod volume) := by
  let Z := Function.uncurry (kernel f g)
  have hD := hg.continuous_fderiv le_rfl
  have hm : Measurable Z := by
    unfold Z Function.uncurry kernel
    have ha := (hD.comp (continuous_fst (Y := Velocity))).clm_apply
      (continuous_snd.sub continuous_fst)
    exact (hf.measurable.comp measurable_snd).mul
      (ha.measurable.div ((continuous_snd.sub continuous_fst).norm.pow 3).measurable)
  have hi (v) := ((hw.hardy v).1).const_mul ‖fderiv ℝ g v‖
  have hz (v) : Integrable (kernel f g v) := (hi v).mono'
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (kernel_bound hw g v)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hz,?_⟩
  have hd : Integrable (fderiv ℝ g) := hD.integrable_of_hasCompactSupport (hc.fderiv ℝ)
  refine (hd.norm.mul_const I).mono'
    hm.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (integral_mono_ae (hz v).norm (hi v) (kernel_bound hw g v)).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hw.hardy v).2 (norm_nonneg _))

private theorem compact_weight (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, FluxWeight g C 1 := by
  let h (v : Velocity) := g v * (bracket v ^ 2 * exp (‖v‖ ^ 2))
  have h₁ : Continuous h := by unfold h bracket; fun_prop
  have h₂ : HasCompactSupport h := hc.mul_right
  obtain ⟨C,hC⟩ := h₂.exists_bound_of_continuous h₁
  refine ⟨C,hg.aestronglyMeasurable,(norm_nonneg _).trans (hC 0),zero_lt_one,?_⟩
  filter_upwards with v
  have hb := hC v
  unfold h at hb
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le),
    ← mul_assoc] at hb
  rw [neg_one_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact hb

private theorem kernel_first (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (f : Velocity → ℝ)
    (w : Velocity) (hi : Integrable (fun v => kernel f g v w)) :
    (∫ v, kernel f g v w) = f w * (4 * π * g w) := by
  obtain ⟨C,hC⟩ := compact_weight hg.continuous hc
  by_cases hw : f w = 0
  · simp [kernel, hw]
  have h := (integrable_comp_sub_left _ w).mpr hi
  simp only [kernel, sub_sub_cancel] at h
  have hz := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hw) _).mp h
  rw [← integral_sub_left_eq_self _ volume w]
  simp only [kernel, sub_sub_cancel, integral_const_mul]
  rw [hC.coulomb_radial_integral (hg.differentiable le_rfl) w hz]

private theorem expand (L : Velocity →L[ℝ] ℝ) (z : Velocity) :
    (∑ i, L (axis i) * coulombScalar (axis i) z) = L z / ‖z‖ ^ 3 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : e i = axis i := EuclideanSpace.basisFun_apply _ _ _
  have hs := congrArg L (e.sum_repr' z)
  simp only [map_sum, map_smul, smul_eq_mul] at hs
  have hm (i : Fin 3) : L (e i) * ⟪z,e i⟫_ℝ = ⟪e i,z⟫_ℝ * L (e i) := by
    rw [mul_comm, real_inner_comm]
  simp only [← he, coulombScalar, ← mul_div_assoc, ← Finset.sum_div, hm, hs]

private theorem kernel_second (hw : Data f I) (g : Velocity → ℝ) (v : Velocity) :
    (∫ w, kernel f g v w) = -drift f g v := by
  have hi (i) := (hw.moment_integrable v (axis i)).const_mul (fderiv ℝ g v (axis i))
  simp only [drift, coulombMoment, ← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => hi i), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [← mul_assoc, ← Finset.sum_mul, expand, kernel]
  rw [← neg_sub v w, map_neg, norm_neg]
  ring

/-- Weak divergence of the convolved Coulomb field, with no hypothesis
on decay of any spatial derivative of the density. -/
theorem coulomb_weak_trace (hw : Data f I) (hf : Continuous f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (drift f g) ∧ (∫ v, drift f g v) = -4 * π * ∫ v, f v * g v := by
  have hi := kernel_integrable hw hf hg hc
  have hd : Integrable (drift f g) := by
    refine hi.integral_prod_left.neg.congr (ae_of_all _ fun v => ?_)
    change -(∫ w, kernel f g v w) = _
    rw [kernel_second hw, neg_neg]
  have he := integral_integral_swap hi
  rw [integral_congr_ae (ae_of_all _ (kernel_second hw g)), integral_neg] at he
  have h₁ : (∫ w, ∫ v, kernel f g v w) = 4 * π * ∫ w, f w * g w := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hi.prod_left_ae] with w h
    rw [kernel_first hg hc f w h]
    ring
  exact ⟨hd, by linarith only [he,h₁]⟩

end FengWangKac.FiniteCeiling.Data
