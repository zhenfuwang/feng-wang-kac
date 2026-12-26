import FengWangKac.LandauDerivative

/-!
# Landau coefficients for a bounded probability density

The density itself controls both inverse powers of the relative speed
at distances at least one. At smaller distances the uniform bound on
the density leaves a translated locally integrable inverse square.
The majorant has constant integral, which permits differentiation with
the moving singularity. No moments are needed for these upper bounds.
-/

noncomputable section
open MeasureTheory Real Metric Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.MomentCoefficient

variable {f : Velocity → ℝ} {K : ℝ}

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

private theorem inverse_bounds (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w) (hb : ∀ w, f w ≤ K)
    (v w : Velocity) (hne : v ≠ w) :
    ‖f w‖ / ‖v-w‖ ≤ bound K f v w ∧ ‖f w‖ / ‖v-w‖ ^ 2 ≤ bound K f v w := by
  rw [Real.norm_of_nonneg (hn w)]
  have hd := norm_sub_pos_iff.mpr hne
  rcases le_total ‖v-w‖ 1 with h | h
  · have he : f w / ‖v-w‖ ^ 2 ≤ bound K f v w := by
      have hz : v-w ∈ closedBall (0 : Velocity) 1 := by simpa using h
      rw [bound,fluxSingularity,indicator_of_mem hz,← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right (hb w) (sq_nonneg _)).trans (le_add_of_nonneg_left (hn _))
    exact ⟨(div_le_div_of_nonneg_left (hn w) (sq_pos_of_pos hd)
      (by rw [sq]; exact mul_le_of_le_one_right hd.le h)).trans he,he⟩
  · have he : f w ≤ bound K f v w :=
      le_add_of_nonneg_right (mul_nonneg hK (singular_nonneg _))
    exact ⟨(div_le_self (hn w) h).trans he,(div_le_self (hn w) (one_le_pow₀ h)).trans he⟩

private theorem kernel_bound (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w) (hb : ∀ w, f w ≤ K)
    (v p : Velocity) :
    ∀ᵐ w ∂volume, ‖landauKernel p (v-w) * f w‖ ≤ ‖p‖ ^ 2 * bound K f v w := by
  filter_upwards [ae_velocity_ne v] with w hw
  have he : ‖landauKernel p (v-w)‖ ≤ ‖p‖ ^ 2 / ‖v-w‖ := by
    rw [landauKernel,Real.norm_eq_abs,sq,mul_div_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _))
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left (inverse_bounds hK hn hb v w hw).1 (sq_nonneg ‖p‖)
    using 1
  ring

theorem kernel_integrable (hK : 0 ≤ K) (hi : Integrable f)
    (hn : ∀ w, 0 ≤ f w) (hb : ∀ w, f w ≤ K) (v p : Velocity) :
    Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w) := by
  have hz : Continuous (fun w : Velocity => v-w) := continuous_const.sub continuous_id
  have hm : Measurable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ) := by
    simp only [coulomb_quadratic,cross_norm_sq]
    exact ((hz.norm.measurable.pow_const 2).mul_const _ |>.sub
      ((hz.inner (𝕜 := ℝ) continuous_const).measurable.pow_const 2)).div
        (hz.norm.measurable.pow_const 3)
  exact ((bound_int (K := K) hi v).const_mul _).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) (kernel_bound hK hn hb v p)

private theorem derivative_bound (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w) (hb : ∀ w, f w ≤ K)
    (v p : Velocity) :
    ∀ᵐ w ∂volume, ‖landauIntegrandDerivative f v p w‖ ≤
      10 * ‖p‖ ^ 2 * bound K f v w := by
  filter_upwards [ae_velocity_ne v] with w hw
  rw [landauIntegrandDerivative,norm_smul]
  refine (mul_le_mul_of_nonneg_left
    (landauKernel_derivative_le p (sub_ne_zero.mpr hw)) (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left (inverse_bounds hK hn hb v w hw).2
    (by positivity : 0 ≤ 10 * ‖p‖ ^ 2) using 1
  ring

private theorem derivative_int (hK : 0 ≤ K) (hi : Integrable f)
    (hn : ∀ w, 0 ≤ f w) (hb : ∀ w, f w ≤ K) (v p : Velocity) :
    Integrable (landauIntegrandDerivative f v p) := by
  have hm : Measurable (fun w => fderiv ℝ (landauKernel p) (v-w)) :=
    (measurable_fderiv ℝ _).comp (measurable_const.sub measurable_id)
  exact ((bound_int (K := K) hi v).const_mul _).mono'
    (hi.aestronglyMeasurable.smul hm.aestronglyMeasurable) (derivative_bound hK hn hb v p)

private theorem kernel_difference (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w)
    (hb : ∀ w, f w ≤ K) (v p x : Velocity) :
    ∀ᵐ w ∂volume, ‖landauKernel p (x-w) * f w - landauKernel p (v-w) * f w‖ ≤
      5 * ‖p‖ ^ 2 * (bound K f x w + bound K f v w) * ‖x-v‖ := by
  filter_upwards [ae_velocity_ne x,ae_velocity_ne v] with w hx hv
  have ht : ‖f w‖ / (‖x-w‖ * ‖v-w‖) ≤ ‖f w‖ / ‖x-w‖ ^ 2 + ‖f w‖ / ‖v-w‖ ^ 2 := by
    have hx' := norm_sub_pos_iff.mpr hx
    have hv' := norm_sub_pos_iff.mpr hv
    field_simp
    linarith only [mul_nonneg (norm_nonneg (f w)) (sq_nonneg (‖x-w‖ - ‖v-w‖)),
      mul_nonneg (norm_nonneg (f w)) (mul_pos hx' hv').le]
  have he := ht.trans (add_le_add (inverse_bounds hK hn hb x w hx).2
    (inverse_bounds hK hn hb v w hv).2)
  rw [← sub_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right
    (landauKernel_difference p (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hv)) (norm_nonneg _)).trans ?_
  rw [sub_sub_sub_cancel_right]
  convert mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 5 * ‖p‖ ^ 2 * ‖x-v‖)
    using 1 <;> ring

theorem hasFDerivAt (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w)
    (hm : (∫ w, f w) = 1) (hb : ∀ w, f w ≤ K) (v p : Velocity) :
    HasFDerivAt (fun x => landauQuadratic f x p)
      (∫ w, landauIntegrandDerivative f v p w) v := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hz := bound_int (K := K) hi
  refine hasFDerivAt_integral_moving_bound (fun x w => landauKernel p (x-w) * f w)
    (fun x w => 5 * ‖p‖ ^ 2 * (bound K f x w + bound K f v w))
    (landauIntegrandDerivative f v p) v (fun x => kernel_integrable hK hi hn hb x p)
    (derivative_int hK hi hn hb v p) (ae_landauIntegrandDerivative f v p)
    ?_ ?_ ?_ (kernel_difference hK hn hb v p) ?_
  · exact fun x => ((hz x).add (hz v)).const_mul _
  · intro x
    rw [integral_const_mul,integral_const_mul,integral_add (hz x) (hz v),
      integral_add (hz v) (hz v),bound_mass hm x,bound_mass hm v]
  · exact fun x => ae_of_all _ fun w => mul_nonneg (by positivity)
      (add_nonneg (bound_nonneg hK hn x w) (bound_nonneg hK hn v w))
  · exact (bound_continuous K f v).mono fun w hw => continuousAt_const.mul
      (hw.add continuousAt_const)

def upper (K : ℝ) : ℝ := 10 * (1 + K * ∫ z, fluxSingularity z)

theorem upper_pos (hK : 0 ≤ K) : 0 < upper K := by
  have h : 0 ≤ ∫ z, fluxSingularity z := integral_nonneg singular_nonneg
  unfold upper
  positivity

theorem estimates (hK : 0 ≤ K) (hn : ∀ w, 0 ≤ f w)
    (hm : (∫ w, f w) = 1) (hb : ∀ w, f w ≤ K) (v p : Velocity) :
    landauQuadratic f v p ≤ upper K * ‖p‖ ^ 2 ∧
    DifferentiableAt ℝ (fun x => landauQuadratic f x p) v ∧
    ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ upper K * ‖p‖ ^ 2 := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hz := bound_int (K := K) hi v
  have hd := hasFDerivAt hK hn hm hb v p
  refine ⟨?_,hd.differentiableAt,?_⟩
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hz.const_mul _) (kernel_bound hK hn hb v p)).trans ?_
    rw [integral_const_mul,bound_mass hm,upper]
    have h : 0 ≤ ∫ z, fluxSingularity z := integral_nonneg singular_nonneg
    linarith only [mul_nonneg (by positivity : 0 ≤ 1 + K * ∫ z, fluxSingularity z) (sq_nonneg ‖p‖)]
  · rw [hd.fderiv]
    refine (norm_integral_le_of_norm_le (hz.const_mul _)
      (derivative_bound hK hn hb v p)).trans_eq ?_
    rw [integral_const_mul,bound_mass hm,upper]
    ring

end FengWangKac.MomentCoefficient
