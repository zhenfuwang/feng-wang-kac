import FengWangKac.LandauSecondKernel
import FengWangKac.LandauDerivativeAnisotropicIntegral

/-!
# Cancellation for densities of zero integral

At large observation velocity, subtracting a constant from the kernel
derivative leaves the integral unchanged. The resulting difference gains
one order of decay. No second derivative of the singular kernel has to
be integrated in absolute value.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {g : Velocity → ℝ} {K a B b : ℝ}

private theorem unweighted (h : FluxWeight g K a) :
    ∀ᵐ w ∂volume, ‖g w‖ ≤ K * exp (-a * ‖w‖ ^ 2) := by
  filter_upwards [h.bound] with w hw
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (bracket_ge_one w))).trans hw

theorem FluxWeight.integrable (h : FluxWeight g K a) : Integrable g :=
  ((gaussian_integrable_velocity h.pos).const_mul K).mono' h.measurable (unweighted h)

private theorem large_velocity {v : Velocity} (hv : 1 ≤ ‖v‖) :
    bracket v ≤ 2 * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [bracket_sq]
  nlinarith

private theorem double_inverse (h : FluxWeight g K a) {v : Velocity} (hv : 1 ≤ ‖v‖) :
    ∀ᵐ w ∂volume, ‖g w‖ * ((‖v-w‖ ^ 2)⁻¹ + (‖v‖ ^ 2)⁻¹) ≤
      8 * K / bracket v ^ 2 * fluxEnvelope a v w := by
  have hk := h.nonneg
  have hn := zero_lt_one.trans_le hv
  have hb := bracket_pos v
  filter_upwards [unweighted h, h.inverse_distance_bounds v] with w hw hi
  have he := fluxEnvelope_nonneg a v w
  have hs : ‖g w‖ / ‖v‖ ^ 2 ≤ 4 * K / bracket v ^ 2 * fluxEnvelope a v w := by
    have ht := hw.trans (mul_le_mul_of_nonneg_left (gaussian_le_fluxEnvelope a v w) hk)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul ht (pow_le_pow_left₀ hb.le (large_velocity hv) 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [mul_add, ← div_eq_mul_inv, ← div_eq_mul_inv]
  convert add_le_add hi.2 hs using 1
  ring

private theorem derivative_subtracted
    (h : FluxWeight (fun w => g w * bracket w ^ 2) K a) {v : Velocity} (hv : 1 ≤ ‖v‖)
    (p q : Velocity) :
    ∀ᵐ w ∂volume, ‖g w * (fderiv ℝ (landauKernel p) (v-w) q - fderiv ℝ (landauKernel p) v q)‖ ≤
      (672 * K / bracket v ^ 3 * ‖p‖ ^ 2 * ‖q‖) * fluxEnvelope a v w := by
  have hb := bracket_pos v
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hv)
  filter_upwards [double_inverse h hv, ae_velocity_ne v] with w hw hne
  let A := (‖v-w‖ ^ 2)⁻¹ + (‖v‖ ^ 2)⁻¹
  have ha : 0 ≤ A := by unfold A; positivity
  have hs := landauKernel_derivative_difference p q hn (sub_ne_zero.mpr hne)
  rw [sub_right_comm, sub_self, zero_sub, norm_neg] at hs
  have hbr : ‖w‖ ≤ bracket w ^ 2 :=
    (norm_le_bracket w).trans (le_self_pow₀ (bracket_ge_one w) (by decide))
  have hgw : ‖g w‖ * ‖w‖ * A ≤ 8 * K / bracket v ^ 2 * fluxEnvelope a v w := by
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)] at hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr (norm_nonneg _)) ha).trans hw
  rw [norm_mul, Real.norm_eq_abs (fderiv _ _ _ _ - _)]
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ 2 * ‖g w‖ * (‖v‖ * |fderiv ℝ (landauKernel p) (v-w) q -
        fderiv ℝ (landauKernel p) v q|) := by
      linarith only [mul_le_mul_of_nonneg_right (large_velocity hv)
        (mul_nonneg (norm_nonneg (g w)) (abs_nonneg
          (fderiv ℝ (landauKernel p) (v-w) q - fderiv ℝ (landauKernel p) v q)))]
    _ ≤ 2 * ‖g w‖ * (42 * ‖p‖ ^ 2 * ‖q‖ * ‖w‖ * A) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 84 * ‖p‖ ^ 2 * ‖q‖ * (‖g w‖ * ‖w‖ * A) := by ring
    _ ≤ 84 * ‖p‖ ^ 2 * ‖q‖ * (8 * K / bracket v ^ 2 * fluxEnvelope a v w) :=
      mul_le_mul_of_nonneg_left hgw (by positivity)
    _ = _ := by field_simp; ring

theorem FluxWeight.landau_derivative_zero_mean (h : FluxWeight g K a)
    (h₂ : FluxWeight (fun w => g w * bracket w ^ 2) B b)
    (hm : (∫ w, g w) = 0) (v p q : Velocity) :
    |fderiv ℝ (fun x => landauQuadratic g x p) v q| ≤
      (80 * K * fluxEnvelopeMass a + 672 * B * fluxEnvelopeMass b) / bracket v ^ 3 *
        ‖p‖ ^ 2 * ‖q‖ := by
  have hb := bracket_pos v
  have hK := h.nonneg
  have hB := h₂.nonneg
  have ha := fluxEnvelopeMass_nonneg h.pos
  have hbm := fluxEnvelopeMass_nonneg h₂.pos
  rcases le_total ‖v‖ 1 with hv | hv
  · have hv' : bracket v ≤ 2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [bracket_sq]
      nlinarith [norm_nonneg v]
    rw [← Real.norm_eq_abs]
    apply ((fderiv ℝ (fun x => landauQuadratic g x p) v).le_opNorm q).trans
    refine mul_le_mul_of_nonneg_right ((h.landau_derivative_upper v p).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hv' (mul_nonneg hK ha), mul_nonneg hB hbm]
  · have hi := h.integrable
    have hd : Integrable (fun w => g w * fderiv ℝ (landauKernel p) (v-w) q) :=
      (h.landau_derivative_integrable v p).apply_continuousLinearMap q
    have heq : fderiv ℝ (fun x => landauQuadratic g x p) v q =
        ∫ w, g w * (fderiv ℝ (landauKernel p) (v-w) q - fderiv ℝ (landauKernel p) v q) := by
      simp_rw [mul_sub]
      rw [integral_sub hd (hi.mul_const _), integral_mul_const, hm, zero_mul, sub_zero,
        h.landau_fderiv_apply]
    rw [heq, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((fluxEnvelope_integrable h₂.pos v).const_mul _)
      (derivative_subtracted h₂ hv p q)).trans ?_
    rw [integral_const_mul, integral_fluxEnvelope h₂.pos]
    calc
      _ = 672 * B * fluxEnvelopeMass b / bracket v ^ 3 * ‖p‖ ^ 2 * ‖q‖ := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

end FengWangKac
