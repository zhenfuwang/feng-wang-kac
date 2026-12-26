import FengWangKac.MomentCoefficientUpper
import FengWangKac.MomentGrowthKernel

/-!
# Decay of the Landau coefficients from bounded density and a moment

For Lemma 2.1(3), a ball of radius ⟨v⟩⁻² handles both singular powers
of the separation. Outside this ball either the separation is at least
⟨v⟩/2 or the integration variable has bracket at least ⟨v⟩/2.
The sixth moment then suffices even for the differentiated kernel.
-/

noncomputable section
open MeasureTheory Metric Set Real
open scoped InnerProductSpace

namespace FengWangKac.PreliminaryKernel

open MomentGrowth

variable {f : Velocity → ℝ} {K M : ℝ} {n : ℕ}

private def majorant (n : ℕ) (K : ℝ) (f : Velocity → ℝ) (v w : Velocity) : ℝ :=
  64 * (bracket w ^ n * f w) +
    K * bracket v ^ 2 * singular ((bracket v ^ 2)⁻¹) (v-w)

private theorem far_bound (hn : 6 ≤ n) (v w : Velocity) (hd : 0 < ‖v-w‖)
    (hr : (bracket v ^ 2)⁻¹ ≤ ‖v-w‖) :
    bracket v ^ 2 / ‖v-w‖ ^ 2 ≤ 64 * bracket w ^ n := by
  have hv := bracket_pos v
  have hw := bracket_ge_one w
  rcases le_total (bracket v) (2 * ‖v-w‖) with h | h
  · calc
      _ ≤ (2 * ‖v-w‖) ^ 2 / ‖v-w‖ ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hv.le h 2) (sq_nonneg _)
      _ = 4 := by field_simp; ring
      _ ≤ _ := by linarith only [one_le_pow₀ (n := n) hw]
  · have he : bracket v ≤ 2 * bracket w := by linarith only [bracket_le_dist_add v w,h]
    calc
      _ ≤ bracket v ^ 2 / ((bracket v ^ 2)⁻¹) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) hr 2)
      _ = bracket v ^ 6 := by field_simp
      _ ≤ (2 * bracket w) ^ 6 := pow_le_pow_left₀ hv.le he 6
      _ = 64 * bracket w ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hn) (by norm_num)

private theorem inverse_bounds (hn : 6 ≤ n) (hK : 0 ≤ K) (hf : ∀ w, 0 ≤ f w)
    (hb : ∀ w, f w ≤ K) (v w : Velocity) (hne : v ≠ w) :
    ‖f w‖ / ‖v-w‖ ≤ majorant n K f v w / bracket v ∧
    ‖f w‖ / ‖v-w‖ ^ 2 ≤ majorant n K f v w / bracket v ^ 2 := by
  have hd := norm_sub_pos_iff.mpr hne
  have hv := bracket_pos v
  have hw := hf w
  have h₀ : f w ≤ 64 * (bracket w ^ n * f w) := by
    linarith only [hw,le_mul_of_one_le_left hw (one_le_pow₀ (n := n) (bracket_ge_one w))]
  have h₁ : f w ≤ majorant n K f v w :=
    h₀.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (singular_nonneg _ _)))
  have h₂ : bracket v ^ 2 / ‖v-w‖ ^ 2 * f w ≤ majorant n K f v w := by
    rcases le_total ‖v-w‖ ((bracket v ^ 2)⁻¹) with h | h
    · have hz : v-w ∈ closedBall (0 : Velocity) ((bracket v ^ 2)⁻¹) := by simpa using h
      rw [majorant,singular,indicator_of_mem hz]
      refine le_add_of_nonneg_of_le (hw.trans h₀) ?_
      refine (mul_le_mul_of_nonneg_left (hb w) (by positivity :
        0 ≤ bracket v ^ 2 / ‖v-w‖ ^ 2)).trans_eq ?_
      ring
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (singular_nonneg _ _))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (far_bound hn v w hd h) hw
  rw [Real.norm_of_nonneg hw,le_div_iff₀ hv,le_div_iff₀ (sq_pos_of_pos hv)]
  constructor
  · have hh : 2 * (bracket v / ‖v-w‖) ≤ 1 + bracket v ^ 2 / ‖v-w‖ ^ 2 := by
      rw [← div_pow]
      linarith only [sq_nonneg (bracket v / ‖v-w‖ - 1)]
    rw [show f w / ‖v-w‖ * bracket v = bracket v / ‖v-w‖ * f w by ring]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hh hw]
  · convert h₂ using 1
    ring

private theorem majorant_integral (hi : Integrable (fun w => bracket w ^ n * f w))
    (hm : (∫ w, bracket w ^ n * f w) ≤ M) (v : Velocity) :
    Integrable (majorant n K f v) ∧
    (∫ w, majorant n K f v w) ≤ 64 * M + K * ∫ z, fluxSingularity z := by
  have hv := bracket_pos v
  let R := (bracket v ^ 2)⁻¹
  have hr : 0 < R := by unfold R; positivity
  have hz : Integrable (fun w => singular R (v-w)) :=
    (integrable_comp_sub_left (singular R) v).mpr (integrable_inverse_square_ball R)
  refine ⟨(hi.const_mul 64).add (hz.const_mul _),?_⟩
  unfold majorant
  rw [integral_add (hi.const_mul 64) (hz.const_mul (K * bracket v ^ 2)),
    integral_const_mul, integral_const_mul, integral_sub_left_eq_self (singular R),
    singular_mass hr]
  refine add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) (le_of_eq ?_)
  unfold R
  field_simp

/-- A single constant for the coefficient and its spatial derivative. -/
def constant (K M : ℝ) := 10 * (64 * M + K * ∫ z, fluxSingularity z)

theorem constant_pos (hK : 0 ≤ K) (hM : 0 < M) : 0 < constant K M := by
  have hs : 0 ≤ ∫ z, fluxSingularity z :=
    integral_nonneg (singular_nonneg 1)
  unfold constant
  positivity

/-- The two upper estimates in quadratic form for any natural moment order
at least six. Differentiation requires no additional regularity of f. -/
theorem estimates (hn : 6 ≤ n) (hK : 0 ≤ K) (hM : 0 < M) (hf : ∀ w, 0 ≤ f w)
    (hm : (∫ w, f w) = 1) (hb : ∀ w, f w ≤ K)
    (hi : Integrable (fun w => bracket w ^ n * f w))
    (hbound : (∫ w, bracket w ^ n * f w) ≤ M) (v p : Velocity) :
    |landauQuadratic f v p| ≤ constant K M / bracket v * ‖p‖ ^ 2 ∧
    DifferentiableAt ℝ (fun x => landauQuadratic f x p) v ∧
    ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤
      constant K M / bracket v ^ 2 * ‖p‖ ^ 2 := by
  obtain ⟨hu,hw⟩ := majorant_integral (K := K) hi hbound v
  have hd := MomentCoefficient.hasFDerivAt hK hf hm hb v p
  have hv := bracket_pos v
  refine ⟨?_,hd.differentiableAt,?_⟩
  · have h₁ : ∀ᵐ w ∂volume, ‖landauKernel p (v-w) * f w‖ ≤
        ‖p‖ ^ 2 / bracket v * majorant n K f v w := by
      filter_upwards [ae_velocity_ne v] with w hw
      have he : ‖landauKernel p (v-w)‖ ≤ ‖p‖ ^ 2 / ‖v-w‖ := by
        rw [landauKernel,Real.norm_eq_abs,sq,mul_div_assoc]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _))
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
      convert mul_le_mul_of_nonneg_left (inverse_bounds hn hK hf hb v w hw).1
        (sq_nonneg ‖p‖) using 1 <;> ring
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hu.const_mul _) h₁).trans ?_
    rw [integral_const_mul]
    have hh : (∫ w, majorant n K f v w) ≤ constant K M := by
      unfold constant
      exact hw.trans (le_mul_of_one_le_left
        (add_nonneg (by positivity) (mul_nonneg hK (integral_nonneg (singular_nonneg 1))))
          (by norm_num))
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ‖p‖ ^ 2 / bracket v)).trans_eq ?_
    ring
  · have h₂ : ∀ᵐ w ∂volume, ‖landauIntegrandDerivative f v p w‖ ≤
        10 * ‖p‖ ^ 2 / bracket v ^ 2 * majorant n K f v w := by
      filter_upwards [ae_velocity_ne v] with w hw
      rw [landauIntegrandDerivative,norm_smul]
      refine (mul_le_mul_of_nonneg_left
        (landauKernel_derivative_le p (sub_ne_zero.mpr hw)) (norm_nonneg _)).trans ?_
      convert mul_le_mul_of_nonneg_left (inverse_bounds hn hK hf hb v w hw).2
        (by positivity : 0 ≤ 10 * ‖p‖ ^ 2) using 1 <;> ring
    rw [hd.fderiv]
    refine (norm_integral_le_of_norm_le (hu.const_mul _) h₂).trans ?_
    rw [integral_const_mul,constant]
    refine (mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ 10 * ‖p‖ ^ 2 / bracket v ^ 2)).trans_eq ?_
    ring

end FengWangKac.PreliminaryKernel

namespace FengWangKac

/-- Lemma 2.1(3) with the moment order used to derive the density bound. -/
theorem preliminary_kernel {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) → (∫ w, f w) = 1 →
      (∀ w, f w ≤ K) → Integrable (fun w => bracket w ^ 14 * f w) →
      (∫ w, bracket w ^ 14 * f w) ≤ M → ∀ v p,
      |landauQuadratic f v p| ≤ C / bracket v * ‖p‖ ^ 2 ∧
      DifferentiableAt ℝ (fun x => landauQuadratic f x p) v ∧
      ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ C / bracket v ^ 2 * ‖p‖ ^ 2 :=
  ⟨_,PreliminaryKernel.constant_pos hK.le hM,fun _ =>
    PreliminaryKernel.estimates (by decide : 6 ≤ 14) hK.le hM⟩

end FengWangKac
