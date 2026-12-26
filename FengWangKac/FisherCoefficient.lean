import FengWangKac.FisherHardy
import FengWangKac.MomentCoefficientUpper
import FengWangKac.FluxRewriteMean

/-!
# Uniform diffusion and derivative bounds from Fisher information

The instantaneous Gaussian estimate or boundedness assumption only
justifies differentiating the convolution. The constants in both
bounds depend solely on the inverse-square estimate and the mass.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

namespace FisherCoefficient

variable {f : Velocity → ℝ} {I : ℝ}

def upper (I : ℝ) := 1 + 10 * |I|

theorem upper_pos (I : ℝ) : 0 < upper I := by unfold upper; positivity

theorem kernel (hn : ∀ w, 0 ≤ f w) (hm : (∫ w, f w) = 1)
    (v p : Velocity) (hi : Integrable (fun w => (‖w-v‖ ^ 2)⁻¹ * f w))
    (hb : (∫ w, (‖w-v‖ ^ 2)⁻¹ * f w) ≤ I) :
    landauQuadratic f v p ≤ (1 + I) * ‖p‖ ^ 2 := by
  have hf := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hf.add'' hi).const_mul (‖p‖^2)) ?_).trans ?_
  rotate_left
  · rw [integral_const_mul,integral_add hf hi,hm,mul_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) (sq_nonneg _)
  · filter_upwards with w
    have he : ‖⟪p,coulomb (v-w) p⟫_ℝ‖ ≤ ‖p‖ ^ 2 / ‖v-w‖ := by
      rw [Real.norm_eq_abs,sq,mul_div_assoc]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _))
    have hh : ‖v-w‖⁻¹ ≤ 1 + (‖v-w‖ ^ 2)⁻¹ := by
      rw [← inv_pow]
      linarith only [sq_nonneg (‖v-w‖⁻¹ - 1/2)]
    rw [norm_mul,Real.norm_of_nonneg (hn w),norm_sub_rev w v]
    refine (mul_le_mul_of_nonneg_right he (hn w)).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (sq_nonneg ‖p‖)) (hn w)).trans_eq (by ring)

theorem derivative (hn : ∀ w, 0 ≤ f w) (v p : Velocity)
    (hd : HasFDerivAt (fun x => landauQuadratic f x p)
      (∫ w, landauIntegrandDerivative f v p w) v)
    (hi : Integrable (fun w => (‖w-v‖ ^ 2)⁻¹ * f w))
    (hb : (∫ w, (‖w-v‖ ^ 2)⁻¹ * f w) ≤ I) :
    ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ 10 * I * ‖p‖ ^ 2 := by
  rw [hd.fderiv]
  refine (norm_integral_le_of_norm_le (hi.const_mul (10 * ‖p‖ ^ 2)) ?_).trans ?_
  rotate_left
  · rw [integral_const_mul,mul_right_comm (10:ℝ) I]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · filter_upwards [ae_velocity_ne v] with w hw
    rw [landauIntegrandDerivative,norm_smul,Real.norm_of_nonneg (hn w),norm_sub_rev w v]
    refine (mul_le_mul_of_nonneg_left
      (landauKernel_derivative_le p (sub_ne_zero.mpr hw)) (hn w)).trans_eq ?_
    ring

theorem estimates (hn : ∀ w, 0 ≤ f w) (hm : (∫ w, f w) = 1)
    (hh : ∀ y : Velocity, Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * f w) ∧
      (∫ w, (‖w-y‖ ^ 2)⁻¹ * f w) ≤ I) (p : Velocity)
    (hd : ∀ v, HasFDerivAt (fun x => landauQuadratic f x p)
      (∫ w, landauIntegrandDerivative f v p w) v) :
    Differentiable ℝ (fun x => landauQuadratic f x p) ∧
      ∀ v, landauQuadratic f v p ≤ upper I * ‖p‖ ^ 2 ∧
        ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ upper I * ‖p‖ ^ 2 := by
  refine ⟨fun v => (hd v).differentiableAt,fun v => ?_⟩
  obtain ⟨hi,hb⟩ := hh v
  constructor
  · refine (kernel hn hm v p hi hb).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold upper
    linarith only [le_abs_self I,abs_nonneg I]
  · refine (derivative hn v p (hd v) hi hb).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold upper
    linarith only [le_abs_self I]

theorem bounded {K : ℝ} (hn : ∀ w, 0 ≤ f w) (hm : (∫ w, f w) = 1)
    (hk : ∀ w, f w ≤ K) (hh : ∀ y : Velocity,
      Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * f w) ∧ (∫ w, (‖w-y‖ ^ 2)⁻¹ * f w) ≤ I)
    (p : Velocity) :
    Differentiable ℝ (fun x => landauQuadratic f x p) ∧
      ∀ v, landauQuadratic f v p ≤ upper I * ‖p‖ ^ 2 ∧
        ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ upper I * ‖p‖ ^ 2 :=
  estimates hn hm hh p fun v =>
    MomentCoefficient.hasFDerivAt ((hn 0).trans (hk 0)) hn hm hk v p

end FisherCoefficient

theorem fisher_coefficient (I : ℝ) :
    ∃ C > (0 : ℝ), ∀ (f : Velocity → ℝ) {l L : ℝ}, 0 < l → 0 < L → GaussianProfile l L f →
      (∀ y : Velocity, Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * f w) ∧
        (∫ w, (‖w-y‖ ^ 2)⁻¹ * f w) ≤ I) → ∀ p,
      Differentiable ℝ (fun x => landauQuadratic f x p) ∧
        ∀ v, landauQuadratic f v p ≤ C * ‖p‖ ^ 2 ∧
          ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ C * ‖p‖ ^ 2 := by
  refine ⟨FisherCoefficient.upper I,FisherCoefficient.upper_pos I,?_⟩
  intro f l L hl hL hf hh p
  exact FisherCoefficient.estimates (fun w => (hf.pos w).le) hf.mass hh p
    fun v => (hf.fluxWeight hl hL).landau_hasFDerivAt v p

end FengWangKac
