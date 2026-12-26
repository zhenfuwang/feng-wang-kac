import FengWangKac.SharpSmoothCalculus
import FengWangKac.LandauDerivativeBernsteinBounds

/-!
# Uniform Gaussian bounds for the mollified density
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology ContDiff

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {l L h : ℝ}

theorem smooth_bounds (hf : Continuous f) (h : ℝ) (v : Velocity) {a b : ℝ}
    (hb : ∀ y : Velocity, ‖y‖ ≤ 1 → f (v - h • y) ∈ Icc a b) :
    smooth h f v ∈ Icc a b := by
  have hm (c : ℝ) : (∫ y, kernel y * c) = c := by rw [integral_mul_const,kernel_mass,one_mul]
  have hi := smooth_integrable hf h v
  constructor
  · refine (hm a).symm.trans_le (integral_mono (kernel_integrable.mul_const a) hi fun y => ?_)
    by_cases hy : kernel y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (hb y (kernel_support y (subset_tsupport _ hy))).1 (kernel_nonneg _)
  · refine (integral_mono hi (kernel_integrable.mul_const b) fun y => ?_).trans_eq (hm b)
    by_cases hy : kernel y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (hb y (kernel_support y (subset_tsupport _ hy))).2 (kernel_nonneg _)

private theorem square_le {x z : Velocity} (h : ‖x-z‖ ≤ 1) :
    ‖x‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
  have hx : ‖x‖ ≤ 1 + ‖z‖ :=
    (by simpa using norm_add_le (x-z) z : ‖x‖ ≤ ‖x-z‖ + ‖z‖).trans (add_le_add_right h _)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,sq_nonneg (‖z‖ - 1)]

theorem smooth_integral (hf : PositiveDensity f) (hc : Continuous f) (h : ℝ) :
    (∫ v, smooth h f v) = 1 := by
  let J := fun z : Velocity × Velocity => kernel z.1 * f (z.2 - h • z.1)
  have hJ : Continuous J := (kernel_smooth.continuous.comp continuous_fst).mul
    (hc.comp (continuous_snd.sub (continuous_const.smul continuous_fst)))
  have he (y : Velocity) : (∫ v, f (v - h • y)) = 1 :=
    (integral_sub_right_eq_self (f := f) (h • y)).trans hf.mass
  have hi : Integrable J (volume.prod volume) := by
    refine (integrable_prod_iff hJ.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => ?_,?_⟩
    · exact (Integrable.of_integral_ne_zero ((he y).trans_ne one_ne_zero)).const_mul (kernel y)
    refine kernel_integrable.congr (ae_of_all _ fun y => ?_)
    have hp (v : Velocity) : 0 ≤ J (y,v) := mul_nonneg (kernel_nonneg _) (hf.pos _).le
    simp_rw [Real.norm_of_nonneg (hp _)]
    simp only [J]
    rw [integral_const_mul,he,mul_one]
  unfold smooth
  simp only [smul_eq_mul]
  rw [← integral_integral_swap hi]
  change (∫ y, ∫ v, kernel y * f (v - h • y)) = 1
  simp_rw [integral_const_mul,he,mul_one]
  exact kernel_mass

theorem smooth_gaussian_bounds (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    l * exp (-2*L) * exp (-(2*L) * ‖v‖ ^ 2) ≤ smooth h f v ∧
    smooth h f v ≤ L * exp l * exp (-(l/2) * ‖v‖ ^ 2) := by
  apply smooth_bounds hc h v
  intro y hy
  let z := v - h • y
  obtain ⟨h₁,h₂⟩ := hf.pointwise_bounds hc z
  have hx : ‖z-v‖ ≤ 1 := (shift_le hh v y hy).trans hh'
  have hx' : ‖v-z‖ ≤ 1 := by rwa [norm_sub_rev]
  constructor
  · refine le_trans ?_ h₁
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left (square_le hx) hL.le])) hl.le
  · refine h₂.trans ?_
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left (square_le hx') hl.le])) hL.le

theorem smooth_profile (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (hh : 0 < h) (hh' : h ≤ 1) :
    GaussianProfile (l * exp (-2*L) / 2) (2*L * exp l) (smooth h f) := by
  have hb := smooth_gaussian_bounds hl hL hf hc hh hh'
  refine ⟨⟨fun v => lt_of_lt_of_le (by positivity) (hb v).1,
    smooth_integral hf.toPositiveDensity hc h⟩,ae_of_all _ fun v => ?_,ae_of_all _ fun v => ?_⟩
  · refine le_trans ?_ (hb v).1
    have he : 2*L ≤ 2*L * exp l :=
      le_mul_of_one_le_right (by positivity) (one_le_exp hl.le)
    exact mul_le_mul (half_le_self (by positivity))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg ‖v‖)))
      (exp_pos _).le (by positivity)
  · refine (hb v).2.trans ?_
    have he : l * exp (-2*L) / 2 ≤ l/2 :=
      div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hl.le (exp_le_one_iff.mpr (by linarith))) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg ‖v‖)))
      (exp_pos _).le (by positivity)

end FengWangKac.Sharp
