import FengWangKac.LandauCoefficients
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Radial coefficient decay under a polynomial envelope

The radial direction v can be replaced by w in the Coulomb
quadratic form. Three powers of the integration variable and a
translated inverse-square singularity suffice to estimate the integral.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac

theorem integrable_bracket_inv_four :
    Integrable (fun v : Velocity => (bracket v ^ 4)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Velocity) (μ := volume)
    (r := 4) (by simp [Velocity]; norm_num)
  convert h using 1
  funext v
  rw [show -(4 : ℝ) / 2 = -↑(2 : ℕ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← bracket_sq, ← pow_mul]

private theorem radial_integrand_le (v w : Velocity) :
    ⟪v,coulomb (v-w) v⟫_ℝ ≤ bracket w ^ 2 / ‖v-w‖ := by
  have he : cross (v-w) v = cross (v-w) w :=
    sub_eq_zero.mp (by rw [← map_sub, cross_self_eq_zero])
  rw [coulomb_quadratic,he,← coulomb_quadratic]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [bracket_sq]
  refine (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)).trans ?_
  rw [← mul_div_assoc, ← sq]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

private theorem scalar_polynomial {d b : ℝ} (hd : 0 < d) (hb : 1 ≤ b) :
    (b + d) * b ^ 2 / d / b ^ 7 ≤
      2 * (b ^ 4)⁻¹ + if d ≤ 1 then (d ^ 2)⁻¹ else 0 := by
  have h : 0 < b := zero_lt_one.trans_le hb
  have he : (b + d) * b ^ 2 / d / b ^ 7 = (b ^ 4)⁻¹ / d + (b ^ 5)⁻¹ := by
    field_simp
  have hi : (b ^ 5)⁻¹ ≤ (b ^ 4)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hb (by decide))
  rw [he]
  split_ifs with hle
  · have h₁ : (b ^ 4)⁻¹ / d ≤ (d ^ 2)⁻¹ := by
      rw [div_le_iff₀ hd, sq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hd.ne',mul_one]
      exact (inv_le_one_of_one_le₀ (one_le_pow₀ hb)).trans (one_le_inv₀ hd |>.mpr hle)
    linarith only [hi,h₁,show 0 ≤ (b ^ 4)⁻¹ by positivity]
  · linarith only [hi, div_le_self (by positivity : 0 ≤ (b ^ 4)⁻¹) (le_of_not_ge hle)]

private theorem radial_kernel_bound {v w : Velocity} {P F : ℝ}
    (hF : 0 ≤ F) (hP : 0 < P) (hu : F ≤ P / bracket w ^ 7) (hne : v ≠ w) :
    ⟪v,coulomb (v-w) v⟫_ℝ * F ≤
      P / bracket v * (2 * (bracket w ^ 4)⁻¹ + fluxSingularity (v - w)) := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hw := bracket_pos w
  have hv := bracket_pos v
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  refine (mul_le_mul (mul_le_mul (radial_integrand_le v w) hu hF (by positivity))
    (bracket_le_dist_add v w) hv.le (by positivity)).trans ?_
  have he := scalar_polynomial hd (bracket_ge_one w)
  simp only [fluxSingularity,indicator,mem_closedBall,dist_zero_right]
  convert mul_le_mul_of_nonneg_left he hP.le using 1
  ring

/-- The radial coefficient requires only seventh-power decay. -/
theorem polynomial_radial_upper {P : ℝ} (hP : 0 < P) :
    ∃ C > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) →
      (∀ w, f w ≤ P / bracket w ^ 7) → ∀ v,
      Integrable (fun w => ⟪v,coulomb (v-w) v⟫_ℝ * f w) →
      landauQuadratic f v v ≤ C / bracket v := by
  let B := fun w : Velocity => 2 * (bracket w ^ 4)⁻¹
  let M := (∫ w, B w) + ∫ w, fluxSingularity w
  have hM : 0 ≤ M := add_nonneg (integral_nonneg (fun _ => by unfold B; positivity))
    (integral_nonneg (fun w => indicator_nonneg (fun _ _ => by positivity) w))
  have hi : Integrable B := integrable_bracket_inv_four.const_mul 2
  refine ⟨P * M + 1,by positivity,?_⟩
  intro f hf hu v h
  have hs : Integrable (fun w => fluxSingularity (v-w)) :=
    (integrable_comp_sub_left fluxSingularity v).mpr (integrable_inverse_square_ball 1)
  have he := integral_mono_ae h ((hi.add hs).const_mul (P / bracket v))
    ((ae_velocity_ne v).mono fun w hw => radial_kernel_bound (hf w) hP (hu w) hw)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hi hs,integral_sub_left_eq_self fluxSingularity] at he
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (bracket_pos v).le

end FengWangKac
