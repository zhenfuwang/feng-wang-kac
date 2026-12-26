import FengWangKac.FisherHardy

/-!
# Hardy estimate before strict positivity

At a zero of a differentiable nonnegative density its gradient
vanishes. Thus the identity with the density times the logarithmic
score remains valid. This avoids using a Gaussian lower bound while
obtaining the first uniform upper bound on the diffusion coefficient.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.FiniteCeiling
open FisherHardy

variable {ε : ℝ} {f : Velocity → ℝ}

private theorem gradient_identity (hd : Differentiable ℝ f) (hp : ∀ v, 0 ≤ f v)
    (v : Velocity) : gradient f v = f v • logGradient f v := by
  rcases (hp v).eq_or_lt with hv|hv
  · have hm : IsLocalMin f v := Eventually.of_forall fun x => hv.ge.trans (hp x)
    rw [gradient,hm.fderiv_eq_zero,map_zero,← hv,zero_smul]
  · unfold logGradient logDensity gradient
    rw [fderiv.log (hd v) hv.ne', map_smulₛₗ]
    simp [hv.ne']

private theorem pointwise_nonneg (hd : Differentiable ℝ f) (hp : ∀ v, 0 ≤ f v)
    (he : 0 < ε) (y v : Velocity) :
    radius ε y v * f v ≤ ‖logGradient f v‖ ^ 2 * f v +
      2 * velocityDivergence (fun x => f x • field ε y x) v := by
  rw [velocityDivergence_smul (hd v) (field_diff he y v),
    gradient_identity hd hp,real_inner_smul_left]
  have h := sq_nonneg ‖logGradient f v + field ε y v‖
  rw [norm_add_sq_real] at h
  linarith only [mul_le_mul_of_nonneg_right (divergence_lower he y v) (hp v),
    mul_le_mul_of_nonneg_right (norm_field_sq he y v) (hp v),
    mul_nonneg h (hp v)]

private theorem norm_derivative_nonneg (hd : Differentiable ℝ f) (hp : ∀ v, 0 ≤ f v)
    (he : 0 < ε) (y v : Velocity) :
    ‖fderiv ℝ (fun x => f x • field ε y x) v‖ ≤
      (3 * ε⁻¹) * f v + (1 + ε⁻¹) * (f v + ‖logGradient f v‖ ^ 2 * f v) := by
  rw [fderiv_fun_smul (hd v) (field_diff he y v)]
  refine (norm_add_le _ _).trans ?_
  have h : ‖gradient f v‖ = ‖fderiv ℝ f v‖ := (toDual ℝ Velocity).symm.norm_map _
  rw [norm_smul,Real.norm_of_nonneg (hp v),
    ContinuousLinearMap.norm_smulRight_apply,← h,gradient_identity hd hp,
    norm_smul,Real.norm_of_nonneg (hp v),mul_comm (f v),mul_comm (f v * _)]
  refine add_le_add (mul_le_mul_of_nonneg_right (norm_derivative he y v) (hp v))
    (mul_le_mul (norm_field he y v) ?_ (mul_nonneg (hp v) (norm_nonneg _)) (by positivity))
  linarith only [mul_nonneg (sq_nonneg (‖logGradient f v‖ - 1/2)) (hp v), hp v]

private theorem regularized_nonneg (hd : Differentiable ℝ f) (hp : ∀ v, 0 ≤ f v)
    (hi : Integrable f) (hF : Integrable (fun v => ‖logGradient f v‖ ^ 2 * f v))
    (he : 0 < ε) (y : Velocity) :
    Integrable (fun v => radius ε y v * f v) ∧
      (∫ v, radius ε y v * f v) ≤ ∫ v, ‖logGradient f v‖ ^ 2 * f v := by
  have hr : Differentiable ℝ (radius ε y) := fun v => (radius_deriv he y v).differentiableAt
  have hj : Integrable (fun v => radius ε y v * f v) := by
    refine (hi.const_mul ε⁻¹).mono' (hr.continuous.mul hd.continuous).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (radius_pos he y v).le (hp v))]
    exact mul_le_mul_of_nonneg_right (radius_le he y v) (hp v)
  have hx : Differentiable ℝ (fun x => f x • field ε y x) := hd.smul (field_diff he y)
  have h₁ : Integrable (fun x => f x • field ε y x) := by
    refine (hi.const_mul (1 + ε⁻¹)).mono' hx.continuous.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_smul,Real.norm_of_nonneg (hp v),mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_field he y v) (hp v)
  have h₂ : Integrable (fun v => ‖fderiv ℝ (fun x => f x • field ε y x) v‖) := by
    refine ((hi.const_mul (3 * ε⁻¹)).add ((hi.add hF).const_mul (1 + ε⁻¹))).mono'
      (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_norm]
    exact norm_derivative_nonneg hd hp he y v
  obtain ⟨hdiv,hz⟩ := integral_velocityDivergence hx h₁ h₂
  refine ⟨hj,(integral_mono hj (hF.add'' (hdiv.const_mul 2)) (pointwise_nonneg hd hp he y)).trans_eq ?_⟩
  rw [integral_add hF (hdiv.const_mul 2),integral_const_mul,hz,mul_zero,add_zero]

theorem hardy_nonnegative {I : ℝ}
    (hd : Differentiable ℝ f) (hp : ∀ v, 0 ≤ f v) (hi : Integrable f)
    (hF : Integrable (fun v => ‖logGradient f v‖ ^ 2 * f v))
    (hb : (∫ v, ‖logGradient f v‖ ^ 2 * f v) ≤ I) (y : Velocity) :
    Integrable (fun v => (‖v-y‖ ^ 2)⁻¹ * f v) ∧
      (∫ v, (‖v-y‖ ^ 2)⁻¹ * f v) ≤ I := by
  let e := fun n : ℕ => 1 / ((n:ℝ) + 1)
  let X := fun (n : ℕ) (v : Velocity) => radius (e n) y v * f v
  let Y := fun v : Velocity => (‖v-y‖ ^ 2)⁻¹ * f v
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have hX (n : ℕ) : Integrable (X n) ∧ (∫ v, X n v) ≤ I :=
    (regularized_nonneg hd hp hi hF (he n) y).imp_right (fun h => h.trans hb)
  have hX' (n : ℕ) : 0 ≤ᵐ[volume] X n := ae_of_all _ fun v =>
    mul_nonneg (radius_pos (he n) y v).le (hp v)
  have hY : 0 ≤ᵐ[volume] Y := ae_of_all _ fun v => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hp v)
  have ht : ∀ᵐ v ∂volume, Tendsto (fun n => X n v) atTop (𝓝 (Y v)) := by
    filter_upwards [ae_velocity_ne y] with v hv
    have hr : 0 < ‖v-y‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hv.symm) _
    have hl : Tendsto (fun n => ‖v-y‖ ^ 2 + e n) atTop (𝓝 (‖v-y‖ ^ 2)) := by
      simpa only [add_zero,e] using
        (tendsto_const_nhds (x := ‖v-y‖ ^ 2)).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [X,Y,radius,inv_pow] using (hl.inv₀ hr.ne').mul_const (f v)
  have hl : (∫⁻ v, ENNReal.ofReal (Y v)) ≤ ENNReal.ofReal I := by
    refine le_trans (le_trans (lintegral_congr_ae ?_).le (lintegral_liminf_le'
      (fun n => (hX n).1.aemeasurable.ennreal_ofReal))) ?_
    · filter_upwards [ht] with v hv
      exact (ENNReal.tendsto_ofReal hv).liminf_eq.symm
    · refine liminf_le_of_frequently_le ?_
      refine Eventually.frequently (Eventually.of_forall fun n => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hX n).1 (hX' n)]
      exact ENNReal.ofReal_le_ofReal (hX n).2
  have hy : Integrable Y := ⟨aestronglyMeasurable_of_tendsto_ae _
    (fun n => (hX n).1.aestronglyMeasurable) ht,
    (hasFiniteIntegral_iff_ofReal hY).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI := (integral_nonneg_of_ae (hX' 0)).trans (hX 0).2
  exact ⟨hy,(ENNReal.ofReal_le_ofReal_iff hI).mp
    ((ofReal_integral_eq_lintegral_ofReal hy hY).trans_le hl)⟩

end FengWangKac.FiniteCeiling
