import FengWangKac.FisherCoefficient
import FengWangKac.LocalLandauFiniteProfile
import FengWangKac.MomentCoefficientLower

/-!
# Differentiating the Coulomb diffusion with locally bounded density

Near a fixed velocity v, only the density on the ball of radius two
about v is used to majorize the moving singularity. Farther away,
the mass controls the integral without a pointwise bound.
-/

noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.FiniteCeiling

variable {f : Velocity → ℝ} {K I : ℝ}

private def bound (K : ℝ) (f : Velocity → ℝ) (v w : Velocity) : ℝ :=
  f w + K * fluxSingularity (v-w)

private theorem singular_nonneg (z : Velocity) : 0 ≤ fluxSingularity z :=
  indicator_nonneg (fun _ _ => by positivity) _

private theorem bound_nonneg (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w) (v w : Velocity) :
    0 ≤ bound K f v w :=
  add_nonneg (hn _) (mul_nonneg hK (singular_nonneg _))

private theorem singular_int (v : Velocity) :
    Integrable (fun w => fluxSingularity (v-w)) :=
  (integrable_comp_sub_left fluxSingularity v).mpr (integrable_inverse_square_ball 1)

private theorem bound_int (hi : Integrable f) (v : Velocity) : Integrable (bound K f v) :=
  hi.add ((singular_int v).const_mul K)

private theorem bound_mass (hm : (∫ w, f w) = 1) (v : Velocity) :
    (∫ w, bound K f v w) = 1 + K * ∫ z, fluxSingularity z := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  rw [show bound K f v = fun w => f w + K * fluxSingularity (v-w) from rfl,
    integral_add hi ((singular_int v).const_mul K),integral_const_mul,hm,
    integral_sub_left_eq_self fluxSingularity]

private theorem bound_continuous (K : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    ∀ᵐ w ∂volume, ContinuousAt (fun x => bound K f x w) v := by
  filter_upwards [ae_continuousAt_fluxEnvelope 1 v] with w hw
  have hc : ContinuousAt (fun x => fluxSingularity (x-w)) v := by
    refine (hw.sub (continuousAt_const (y := exp (-(1 : ℝ) * ‖w‖ ^ 2)))).congr ?_
    filter_upwards with x
    exact add_sub_cancel_left (exp (-(1 : ℝ) * ‖w‖ ^ 2)) (fluxSingularity (x-w))
  exact continuousAt_const.add (continuousAt_const.mul hc)

private theorem inverse_bounds (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w) (v : Velocity) (hb : ∀ w, ‖v-w‖ ≤ 1 → f w ≤ K)
    (w : Velocity) (hne : v ≠ w) :
    ‖f w‖ / ‖v-w‖ ≤ bound K f v w ∧ ‖f w‖ / ‖v-w‖ ^ 2 ≤ bound K f v w := by
  rw [Real.norm_of_nonneg (hn w)]
  have hd := norm_sub_pos_iff.mpr hne
  rcases le_total ‖v-w‖ 1 with h | h
  · have he : f w / ‖v-w‖ ^ 2 ≤ bound K f v w := by
      have hz : v-w ∈ closedBall (0 : Velocity) 1 := by simpa using h
      rw [bound,fluxSingularity,indicator_of_mem hz,← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right (hb w h) (sq_nonneg _)).trans (le_add_of_nonneg_left (hn _))
    exact ⟨(div_le_div_of_nonneg_left (hn w) (sq_pos_of_pos hd)
      (by rw [sq]; exact mul_le_of_le_one_right hd.le h)).trans he,he⟩
  · have he : f w ≤ bound K f v w :=
      le_add_of_nonneg_right (mul_nonneg hK (singular_nonneg _))
    exact ⟨(div_le_self (hn w) h).trans he,(div_le_self (hn w) (one_le_pow₀ h)).trans he⟩

private theorem kernel_bound (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w) (v : Velocity) (hb : ∀ w, ‖v-w‖ ≤ 1 → f w ≤ K)
    (p : Velocity) :
    ∀ᵐ w ∂volume, ‖landauKernel p (v-w) * f w‖ ≤ ‖p‖ ^ 2 * bound K f v w := by
  filter_upwards [ae_velocity_ne v] with w hw
  have he : ‖landauKernel p (v-w)‖ ≤ ‖p‖ ^ 2 / ‖v-w‖ := by
    rw [landauKernel,Real.norm_eq_abs,sq,mul_div_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _))
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left (inverse_bounds hK hn v hb w hw).1 (sq_nonneg ‖p‖)
    using 1
  ring

private theorem kernel_integrable (hK : 0 ≤ K) (hi : Integrable f)
    (hn : ∀ w, 0 ≤ f w) (v : Velocity) (hb : ∀ w, ‖v-w‖ ≤ 1 → f w ≤ K) (p : Velocity) :
    Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w) := by
  have hz : Continuous (fun w : Velocity => v-w) := continuous_const.sub continuous_id
  have hm : Measurable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ) := by
    simp only [coulomb_quadratic,cross_norm_sq]
    exact ((hz.norm.measurable.pow_const 2).mul_const _ |>.sub
      ((hz.inner (𝕜 := ℝ) continuous_const).measurable.pow_const 2)).div
        (hz.norm.measurable.pow_const 3)
  exact ((bound_int (K := K) hi v).const_mul _).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) (kernel_bound hK hn v hb p)

private theorem derivative_bound (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w) (v : Velocity) (hb : ∀ w, ‖v-w‖ ≤ 1 → f w ≤ K)
    (p : Velocity) :
    ∀ᵐ w ∂volume, ‖landauIntegrandDerivative f v p w‖ ≤
      10 * ‖p‖ ^ 2 * bound K f v w := by
  filter_upwards [ae_velocity_ne v] with w hw
  rw [landauIntegrandDerivative,norm_smul]
  refine (mul_le_mul_of_nonneg_left
    (landauKernel_derivative_le p (sub_ne_zero.mpr hw)) (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left (inverse_bounds hK hn v hb w hw).2
    (by positivity : 0 ≤ 10 * ‖p‖ ^ 2) using 1
  ring

private theorem derivative_int (hK : 0 ≤ K) (hi : Integrable f)
    (hn : ∀ w, 0 ≤ f w) (v : Velocity) (hb : ∀ w, ‖v-w‖ ≤ 1 → f w ≤ K) (p : Velocity) :
    Integrable (landauIntegrandDerivative f v p) := by
  have hm : Measurable (fun w => fderiv ℝ (landauKernel p) (v-w)) :=
    (measurable_fderiv ℝ _).comp (measurable_const.sub measurable_id)
  exact ((bound_int (K := K) hi v).const_mul _).mono'
    (hi.aestronglyMeasurable.smul hm.aestronglyMeasurable) (derivative_bound hK hn v hb p)

private theorem kernel_difference (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w)
    (v p x : Velocity) (hb : ∀ w, ‖v-w‖ ≤ 1 → f w ≤ K)
    (hb' : ∀ w, ‖x-w‖ ≤ 1 → f w ≤ K) :
    ∀ᵐ w ∂volume, ‖landauKernel p (x-w) * f w - landauKernel p (v-w) * f w‖ ≤
      5 * ‖p‖ ^ 2 * (bound K f x w + bound K f v w) * ‖x-v‖ := by
  filter_upwards [ae_velocity_ne x,ae_velocity_ne v] with w hx hv
  have ht : ‖f w‖ / (‖x-w‖ * ‖v-w‖) ≤ ‖f w‖ / ‖x-w‖ ^ 2 + ‖f w‖ / ‖v-w‖ ^ 2 := by
    have hx' := norm_sub_pos_iff.mpr hx
    have hv' := norm_sub_pos_iff.mpr hv
    field_simp
    linarith only [mul_nonneg (norm_nonneg (f w)) (sq_nonneg (‖x-w‖ - ‖v-w‖)),
      mul_nonneg (norm_nonneg (f w)) (mul_pos hx' hv').le]
  have he := ht.trans (add_le_add (inverse_bounds hK hn x hb' w hx).2
    (inverse_bounds hK hn v hb w hv).2)
  rw [← sub_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right
    (landauKernel_difference p (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hv)) (norm_nonneg _)).trans ?_
  rw [sub_sub_sub_cancel_right]
  convert mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 5 * ‖p‖ ^ 2 * ‖x-v‖)
    using 1 <;> ring

theorem local_kernel (hc : Continuous f) (hn : ∀ w, 0 ≤ f w)
    (hm : (∫ w, f w) = 1) (v p : Velocity) :
    Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w) ∧
    HasFDerivAt (fun x => landauQuadratic f x p)
      (∫ w, landauIntegrandDerivative f v p w) v := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  obtain ⟨K,hK⟩ := (isCompact_closedBall v 2).exists_bound_of_continuousOn hc.continuousOn
  let q := fun x : Velocity => if ‖x-v‖ ≤ 1 then x else v
  have he : q =ᶠ[𝓝 v] id := by
    filter_upwards [closedBall_mem_nhds v zero_lt_one] with x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    exact if_pos hx
  have hv : q v = v := he.eq_of_nhds
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK v (mem_closedBall_self zero_le_two))
  have hb (x w) (hw : ‖q x-w‖ ≤ 1) : f w ≤ K := by
    refine (le_abs_self _).trans (hK w ?_)
    have hx : ‖q x-v‖ ≤ 1 := by
      unfold q
      split_ifs with h
      · exact h
      · simp
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub v (q x) w).trans ?_
    rw [norm_sub_rev v]
    linarith only [hx,hw]
  have hb₀ : ∀ w, ‖v-w‖ ≤ 1 → f w ≤ K := by simpa only [hv] using hb v
  refine ⟨kernel_integrable hK₀ hi hn v hb₀ p,?_⟩
  have hz := bound_int (K := K) hi
  have hd : HasFDerivAt (fun x => landauQuadratic f (q x) p)
      (∫ w, landauIntegrandDerivative f v p w) v := by
    refine hasFDerivAt_integral_moving_bound (fun x w => landauKernel p (q x-w) * f w)
      (fun x w => 5 * ‖p‖ ^ 2 * (bound K f (q x) w + bound K f v w))
      (landauIntegrandDerivative f v p) v
      (fun x => kernel_integrable hK₀ hi hn (q x) (hb x) p)
      (derivative_int hK₀ hi hn v hb₀ p) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [ae_landauIntegrandDerivative f v p] with w hw
      refine hw.congr_of_eventuallyEq ?_
      filter_upwards [he] with x hx
      simp only [hx,id_eq]
    · exact fun x => ((hz (q x)).add (hz v)).const_mul _
    · intro x
      dsimp only
      rw [hv,integral_const_mul,integral_const_mul,integral_add (hz (q x)) (hz v),
        integral_add (hz v) (hz v),bound_mass hm (q x),bound_mass hm v]
    · exact fun x => ae_of_all _ fun w => mul_nonneg (by positivity)
        (add_nonneg (bound_nonneg hK₀ hn (q x) w) (bound_nonneg hK₀ hn v w))
    · intro x
      dsimp only
      rw [hv]
      filter_upwards [kernel_difference hK₀ hn v p (q x) hb₀ (hb x)] with w hw
      refine hw.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity)
        (add_nonneg (bound_nonneg hK₀ hn (q x) w) (bound_nonneg hK₀ hn v w))))
      unfold q
      split_ifs <;> simp
    · filter_upwards [bound_continuous K f v] with w hw
      refine ((continuousAt_const (y := 5 * ‖p‖ ^ 2)).mul
        (hw.add (continuousAt_const (y := bound K f v w)))).congr ?_
      filter_upwards [he] with x hx
      simp only [hx,id_eq]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [he] with x hx
  simp only [hx,id_eq]

structure Data (f : Velocity → ℝ) (I : ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ v, f v) = 1
  hardy : ∀ y, Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * f w) ∧
    (∫ w, (‖w-y‖ ^ 2)⁻¹ * f w) ≤ I

namespace Data

theorem landau_integrable (h : Data f I) (v p : Velocity) :
    Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w) :=
  (local_kernel h.cont h.nonneg h.mass v p).1

theorem landau_hasFDerivAt (h : Data f I) (v p : Velocity) :
    HasFDerivAt (fun x => landauQuadratic f x p)
      (∫ w, landauIntegrandDerivative f v p w) v :=
  (local_kernel h.cont h.nonneg h.mass v p).2

theorem landau_derivative_integrable (h : Data f I) (v p : Velocity) :
    Integrable (landauIntegrandDerivative f v p) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall v 1).exists_bound_of_continuousOn h.cont.continuousOn
  have hK₀ := (norm_nonneg _).trans (hK v (mem_closedBall_self zero_le_one))
  have hi := Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)
  refine derivative_int hK₀ hi h.nonneg v (fun w hw => (le_abs_self _).trans (hK w ?_)) p
  rwa [mem_closedBall,dist_comm,dist_eq_norm]

theorem landau_fderiv_apply (h : Data f I) (v p r : Velocity) :
    fderiv ℝ (fun x => landauQuadratic f x p) v r =
      ∫ w, f w * fderiv ℝ (landauKernel p) (v-w) r := by
  rw [(h.landau_hasFDerivAt v p).fderiv,ContinuousLinearMap.integral_apply
    (h.landau_derivative_integrable v p)]
  rfl

private theorem kernel_product (v p q w : Velocity) :
    ⟪p, coulomb (v-w) q⟫_ℝ * f w =
    (⟪p+q,coulomb (v-w) (p+q)⟫_ℝ * f w -
      ⟪p,coulomb (v-w) p⟫_ℝ * f w - ⟪q,coulomb (v-w) q⟫_ℝ * f w) / 2 := by
  rw [coulomb_polarization]
  unfold landauKernel
  ring

theorem bilinear_integrable (h : Data f I) (v p q : Velocity) :
    Integrable (fun w => ⟪p,coulomb (v-w) q⟫_ℝ * f w) := by
  simp only [kernel_product (f := f) v p q]
  exact (((h.landau_integrable v (p+q)).sub (h.landau_integrable v p)).sub
    (h.landau_integrable v q)).div_const 2

theorem bilinear_polarization (h : Data f I) (v p q : Velocity) :
    landauBilinear f v p q =
      (landauQuadratic f v (p+q) - landauQuadratic f v p - landauQuadratic f v q) / 2 := by
  have hi := h.landau_integrable v
  simp only [landauBilinear, kernel_product (f := f) v p q, integral_div, landauQuadratic]
  have hd : Integrable (fun w => ⟪p+q,coulomb (v-w) (p+q)⟫_ℝ * f w -
      ⟪p,coulomb (v-w) p⟫_ℝ * f w) := (hi (p+q)).sub (hi p)
  rw [integral_sub hd (hi q), integral_sub (hi (p+q)) (hi p)]

private theorem smooth_landauKernel (p : Velocity) {z : Velocity} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (landauKernel p) z := by
  have hi : ContDiffAt ℝ 1 (fun z : Velocity => z) z := contDiffAt_id
  have hn := hi.norm ℝ hz
  have hc : ContDiffAt ℝ 1 (fun _ : Velocity => p) z := contDiffAt_const
  have h₀ := norm_ne_zero_iff.mpr hz
  exact hc.inner ℝ ((hn.inv h₀).smul
    (hc.sub (((hi.inner ℝ hc).div (hn.pow 2) (pow_ne_zero _ h₀)).smul hi)))

theorem landau_contDiff (h : Data f I) (p : Velocity) :
    ContDiff ℝ 1 (fun v => landauQuadratic f v p) := by
  let D := fun x => landauIntegrandDerivative f x p
  have hi (x) : Integrable (D x) := h.landau_derivative_integrable x p
  have he : fderiv ℝ (fun v => landauQuadratic f v p) = fun x => ∫ w, D x w :=
    funext fun x => (h.landau_hasFDerivAt x p).fderiv
  rw [contDiff_one_iff_fderiv, he, continuous_iff_continuousAt]
  refine ⟨fun x => (h.landau_hasFDerivAt x p).differentiableAt, fun v => ?_⟩
  have hi' := Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)
  have hc := h.cont
  have hn := h.nonneg
  have hm := h.mass

  obtain ⟨K,hK⟩ := (isCompact_closedBall v 2).exists_bound_of_continuousOn hc.continuousOn
  let q := fun x : Velocity => if ‖x-v‖ ≤ 1 then x else v
  have he : q =ᶠ[𝓝 v] id := by
    filter_upwards [closedBall_mem_nhds v zero_lt_one] with x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    exact if_pos hx
  have hv : q v = v := he.eq_of_nhds
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK v (mem_closedBall_self zero_le_two))
  have hb (x w) (hw : ‖q x-w‖ ≤ 1) : f w ≤ K := by
    refine (le_abs_self _).trans (hK w ?_)
    have hx : ‖q x-v‖ ≤ 1 := by
      unfold q
      split_ifs with h
      · exact h
      · simp
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub v (q x) w).trans ?_
    rw [norm_sub_rev v]
    linarith only [hx,hw]
  let R (x w : Velocity) := ‖D (q x) w - D v w‖
  let C := 10 * ‖p‖ ^ 2
  let Z (x w : Velocity) := C * (bound K f (q x) w + bound K f v w)
  have henv := bound_int (K := K) hi'
  have hder (x) : ∀ᵐ w ∂volume, ‖D (q x) w‖ ≤ C * bound K f (q x) w :=
    derivative_bound hK₀ hn _ (hb x) p
  have hder₀ : ∀ᵐ w ∂volume, ‖D v w‖ ≤ C * bound K f v w := by
    simpa only [hv] using hder v
  have hr : Tendsto (fun x => ∫ w, R x w) (𝓝 v) (𝓝 0) := by
    refine integral_zero_of_moving_bound R Z v (fun x => ((hi (q x)).sub (hi v)).norm)
      (fun x => ((henv (q x)).add (henv v)).const_mul C) ?_ ?_ ?_ ?_
    · intro x
      unfold Z
      rw [hv, integral_const_mul, integral_const_mul, integral_add (henv (q x)) (henv v),
        integral_add (henv v) (henv v), bound_mass hm (q x), bound_mass hm v]
    · intro x
      filter_upwards [hder x,hder₀] with w hx hw
      unfold Z
      rw [mul_add]
      exact ⟨norm_nonneg _, (norm_sub_le _ _).trans (add_le_add hx hw)⟩
    · filter_upwards [ae_velocity_ne v] with w hw
      have hcont := ((smooth_landauKernel p (sub_ne_zero.mpr hw)).fderiv_right (m := 0)
        (by simp)).continuousAt
      have ht : ContinuousAt (fun x => D x w) v :=
        continuousAt_const.smul (hcont.comp (f := fun x : Velocity => x - w)
          (continuousAt_id.sub continuousAt_const))
      refine (show Tendsto (fun x => ‖D x w - D v w‖) (𝓝 v) (𝓝 0) by
        simpa using (ht.tendsto.sub (tendsto_const_nhds (x := D v w))).norm).congr' ?_
      filter_upwards [he] with x hx
      simp only [R,hx,id_eq]
    · filter_upwards [bound_continuous K f v] with w hw
      refine ((continuousAt_const (y := C)).mul
        (hw.add (continuousAt_const (y := bound K f v w)))).congr ?_
      filter_upwards [he] with x hx
      simp only [Z,hx,id_eq]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr
  filter_upwards [he] with x hx
  rw [← integral_sub (hi x) (hi v)]
  unfold R
  rw [hx,id_eq]
  exact norm_integral_le_integral_norm _

theorem bilinear_contDiff (h : Data f I) (p q : Velocity) :
    ContDiff ℝ 1 (fun v => landauBilinear f v p q) := by
  simp only [h.bilinear_polarization]
  exact (((h.landau_contDiff _).sub (h.landau_contDiff _)).sub (h.landau_contDiff _)).div_const 2


end Data
end FengWangKac.FiniteCeiling
