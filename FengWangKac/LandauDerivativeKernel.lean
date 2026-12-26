import FengWangKac.LandauUpper

/-!
# Difference quotients of the Coulomb quadratic form

Both endpoints contribute a translated inverse square. The derivative
at a single point therefore has an integrable inverse-square bound.
-/

noncomputable section

open MeasureTheory Real Filter
open scoped InnerProductSpace Topology

namespace FengWangKac

/-- Coulomb quadratic form with the direction held fixed. -/
def landauKernel (p z : Velocity) : ℝ := ⟪p, coulomb z p⟫_ℝ

theorem landauKernel_diff (p : Velocity) {z : Velocity} (hz : z ≠ 0) :
    DifferentiableAt ℝ (landauKernel p) z := by
  have hi := differentiableAt_fun_id (𝕜 := ℝ) (x := z)
  have hn := hi.norm ℝ hz
  have hc := differentiableAt_const (𝕜 := ℝ) (x := z) p
  exact hc.inner ℝ ((hn.inv (norm_ne_zero_iff.mpr hz)).smul
    (hc.sub (((hi.inner ℝ hc).mul ((hn.fun_pow 2).inv
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))).smul hi)))

theorem landauKernel_difference (p : Velocity) {z y : Velocity} (hz : z ≠ 0) (hy : y ≠ 0) :
    ‖landauKernel p z - landauKernel p y‖ ≤ 5 * ‖p‖ ^ 2 / (‖z‖ * ‖y‖) * ‖z - y‖ := by
  have hz' := norm_pos_iff.mpr hz
  have hy' := norm_pos_iff.mpr hy
  have he := coulomb_difference (q := p) (p := p) (z := z) hy
    (show 0 ≤ ‖p‖ / ‖z‖ by positivity) (div_mul_cancel₀ _ hz'.ne').ge
  rw [sub_self, norm_zero, mul_zero, zero_add] at he
  rw [landauKernel, landauKernel, ← inner_sub_right, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  field_simp at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he (norm_nonneg p)]

theorem landauKernel_derivative_le (p : Velocity) {y : Velocity} (hy : y ≠ 0) :
    ‖fderiv ℝ (landauKernel p) y‖ ≤ 10 * ‖p‖ ^ 2 / ‖y‖ ^ 2 := by
  have hy' := norm_pos_iff.mpr hy
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hy'))]
    with z hz
  have hz' := (half_pos hy').trans hz
  refine (landauKernel_difference p (norm_pos_iff.mp hz') hy).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ 5 * ‖p‖ ^ 2 / (‖y‖ / 2 * ‖y‖) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hz.le hy'.le)
    _ = _ := by ring

variable {f : Velocity → ℝ} {K a : ℝ}

/-- Kernel derivative times the density in the integral formula. -/
def landauIntegrandDerivative (f : Velocity → ℝ) (v p w : Velocity) : Velocity →L[ℝ] ℝ :=
  f w • fderiv ℝ (landauKernel p) (v - w)

theorem ae_landauIntegrandDerivative (f : Velocity → ℝ) (v p : Velocity) :
    ∀ᵐ w ∂volume, HasFDerivAt (fun x => landauKernel p (x-w) * f w)
      (landauIntegrandDerivative f v p w) v := by
  filter_upwards [ae_velocity_ne v] with w hw
  have hd := (landauKernel_diff p (sub_ne_zero.mpr hw)).hasFDerivAt
  have he := (hd.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const w)).const_smul (f w)
  simpa [Function.comp_def, smul_eq_mul, mul_comm, landauIntegrandDerivative] using he

theorem FluxWeight.landau_derivative_majorant (h : FluxWeight f K a) (v p : Velocity) :
    ∀ᵐ w ∂volume, ‖landauIntegrandDerivative f v p w‖ ≤
      (40 * K / bracket v ^ 2 * ‖p‖ ^ 2) * fluxEnvelope a v w := by
  filter_upwards [ae_velocity_ne v, h.inverse_distance_bounds v] with w hne hw
  rw [landauIntegrandDerivative, norm_smul]
  refine (mul_le_mul_of_nonneg_left
    (landauKernel_derivative_le p (sub_ne_zero.mpr hne)) (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left hw.2 (by positivity : 0 ≤ 10 * ‖p‖ ^ 2) using 1 <;> ring

theorem FluxWeight.landau_derivative_integrable (h : FluxWeight f K a) (v p : Velocity) :
    Integrable (landauIntegrandDerivative f v p) := by
  have hm : Measurable (fun w => fderiv ℝ (landauKernel p) (v - w)) :=
    (measurable_fderiv ℝ _).comp (measurable_const.sub measurable_id)
  exact ((fluxEnvelope_integrable h.pos v).const_mul _).mono'
    (h.measurable.smul hm.aestronglyMeasurable) (h.landau_derivative_majorant v p)

private theorem div_mul_le_sum {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) :
    t / (x * y) ≤ t / x ^ 2 + t / y ^ 2 := by
  field_simp
  linarith only [mul_nonneg ht (sq_nonneg (x - y)), mul_nonneg ht (mul_pos hx hy).le]

private theorem FluxWeight.inverse_square_le (h : FluxWeight f K a) (x : Velocity) :
    ∀ᵐ w ∂volume, ‖f w‖ / ‖x - w‖ ^ 2 ≤ 4 * K * fluxEnvelope a x w := by
  filter_upwards [h.inverse_distance_bounds x] with w hw
  exact hw.2.trans (mul_le_mul_of_nonneg_right
    (div_le_self (mul_nonneg (by norm_num) h.nonneg) (one_le_pow₀ (bracket_ge_one x)))
      (fluxEnvelope_nonneg _ _ _))

theorem FluxWeight.landau_difference (h : FluxWeight f K a) (v p x : Velocity) :
    ∀ᵐ w ∂volume, ‖landauKernel p (x - w) * f w - landauKernel p (v - w) * f w‖ ≤
      20 * K * ‖p‖ ^ 2 * (fluxEnvelope a x w + fluxEnvelope a v w) * ‖x - v‖ := by
  filter_upwards [ae_velocity_ne x, ae_velocity_ne v, h.inverse_square_le x, h.inverse_square_le v]
    with w hx hv hx' hv'
  have he := (div_mul_le_sum (norm_sub_pos_iff.mpr hx)
    (norm_sub_pos_iff.mpr hv) (norm_nonneg (f w))).trans (add_le_add hx' hv')
  rw [← sub_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_right
    (landauKernel_difference p (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hv)) (norm_nonneg _)).trans ?_
  rw [sub_sub_sub_cancel_right]
  convert mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 5 * ‖p‖ ^ 2 * ‖x - v‖) using 1 <;> ring

end FengWangKac
