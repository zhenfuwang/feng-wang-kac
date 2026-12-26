import FengWangKac.ShortHeatEndpointBasic

/-!
# A fixed Gaussian representation for a varying heat scale

After the change of variables the heat kernel is independent of time.
Quadratic polynomial growth then gives an integrable bound even when
the heat scale reaches zero.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortLog

open ShortHeat

variable {s M : ℝ}

theorem scaled_kernel (hs : 0 < s) (z : Velocity) :
    kernel s (√s • z) = (√s ^ 3)⁻¹ * kernel 1 z := by
  have h₁ : (√s)^3 = s ^ (3/2:ℝ) := by
    rw [sqrt_eq_rpow,← rpow_mul_natCast hs.le]
    norm_num
  have h₂ : -(s * ‖z‖^2) / (4*s) = -‖z‖^2 / (4*1) := by field_simp
  rw [kernel,kernel,norm_smul,Real.norm_of_nonneg (sqrt_nonneg s),mul_pow,
    sq_sqrt hs.le,h₂,Real.mul_rpow (by positivity : 0 ≤ 4*π) hs.le,
    rpow_neg hs.le, h₁, mul_one (4 * π)]
  ring

def scaled (φ : Velocity → ℝ) (s : ℝ) (x : Velocity) :=
  ∫ z, kernel 1 z * φ (x - √s • z)

theorem flow_scaled (φ : Velocity → ℝ) (hs : 0 < s) (x : Velocity) :
    flow φ s x = scaled φ s x := by
  let J := fun z => kernel s z * φ (x-z)
  have he : flow φ s x = ∫ z, J z := by
    rw [flow, ← integral_sub_left_eq_self _ volume x]
    simp only [J, sub_sub_cancel]
  apply mul_left_cancel₀ (by positivity : (√s ^ 3)⁻¹ ≠ 0)
  have hv := Measure.integral_comp_smul_of_nonneg volume J _ (hR := sqrt_nonneg s)
  rw [show Module.finrank ℝ Velocity = 3 by simp [Velocity], smul_eq_mul] at hv
  rw [he,← hv]
  unfold scaled
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with z
  simp only [J,scaled_kernel hs,mul_assoc]

theorem scaled_zero (φ : Velocity → ℝ) (x : Velocity) : scaled φ 0 x = φ x := by
  simp only [scaled,Real.sqrt_zero,zero_smul,sub_zero,integral_mul_const,kernel_integral zero_lt_one,
    one_mul]

def heatMoment (z : Velocity) := bracket z ^ 2 * kernel 1 z

theorem heatMoment_integrable : Integrable heatMoment := by
  refine (MomentGrowth.gaussian_power 2 (gain 1) (by norm_num : (0 : ℝ) < 1/4)).congr ?_
  filter_upwards with z
  unfold heatMoment kernel gain
  rw [show -(1/4:ℝ) * ‖z‖^2 = -‖z‖^2/(4*1) by ring]

theorem heatMoment_bound {φ : Velocity → ℝ} (hM : 0 ≤ M)
    (hb : ∀ v, ‖φ v‖ ≤ M * bracket v ^ 2) (hs : s ∈ Icc 0 1) (x z : Velocity) :
    ‖kernel 1 z * φ (x - √s • z)‖ ≤ 2 * M * bracket x ^ 2 * heatMoment z := by
  have he : bracket (x - √s • z) ^ 2 ≤ 2 * bracket x ^ 2 * bracket z ^ 2 := by
    have h := sum_sq (x - √s • z) (-(√s • z))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),
      mul_pow,sq_sqrt hs.1] at h
    simp only [bracket_sq]
    linarith only [h, mul_le_of_le_one_left (sq_nonneg ‖z‖) hs.2,
      mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖z‖)]
  rw [norm_mul,Real.norm_of_nonneg (kernel_pos zero_lt_one z).le]
  refine (mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left he hM))
    (kernel_pos zero_lt_one z).le).trans_eq ?_
  unfold heatMoment
  ring

theorem scaled_bound {φ : Velocity → ℝ} (hM : 0 ≤ M)
    (hb : ∀ v, ‖φ v‖ ≤ M * bracket v ^ 2) (hs : s ∈ Icc 0 1) (x : Velocity) :
    ‖scaled φ s x‖ ≤ 2 * M * bracket x ^ 2 * ∫ z, heatMoment z := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (heatMoment_integrable.const_mul _)
    (ae_of_all _ (heatMoment_bound hM hb hs x))

end FengWangKac.ShortLog
