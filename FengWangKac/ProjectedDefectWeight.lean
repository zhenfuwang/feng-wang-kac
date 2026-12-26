import FengWangKac.ProjectedDefectScores

/-!
# Uniform bounds for the weight and its first two moments

The power in η = ⟨v⟩⁻³ compensates both powers of the velocity in the
second moment. The derivatives of all three moments are bounded.
-/

noncomputable section
open Real
open scoped InnerProductSpace

namespace FengWangKac

theorem norm_fderiv_weight (v : Velocity) : ‖fderiv ℝ weight v‖ ≤ 3 / bracket v ^ 4 := by
  have hb := bracket_pos v
  have hb' : HasFDerivAt bracket ((1 / (2 * bracket v)) • (2 • innerSL ℝ v)) v :=
    ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (1 : ℝ)).sqrt (by dsimp; positivity)
  have hd : HasDerivAt (fun r : ℝ => (r ^ 3)⁻¹)
      (-(3 * bracket v ^ 2) / (bracket v ^ 3) ^ 2) (bracket v) := by
    convert ((hasDerivAt_id' (bracket v)).pow 3).inv (pow_ne_zero _ hb.ne') using 1; norm_num
  have hw := hd.comp_hasFDerivAt v hb'
  change HasFDerivAt weight _ v at hw
  rw [hw.fderiv, norm_smul, norm_smul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm,
    norm_div, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  norm_num
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (norm_le_bracket v) (sq_nonneg (bracket v)), bracket_sq v, congrArg (fun r : ℝ => ‖v‖ * r) (bracket_sq v)]

theorem weight_moments (v : Velocity) :
    weight v ≤ 1 ∧ weight v * ‖v‖ ≤ 1 ∧ weight v * ‖v‖ ^ 2 ≤ 1 := by
  have h := bracket_ge_one v
  have hv := bracket_pos v
  simp only [weight, inv_mul_le_iff₀ (by positivity : 0 < bracket v ^ 3), mul_one]
  exact ⟨inv_le_one_of_one_le₀ (one_le_pow₀ h),
    (norm_le_bracket v).trans (le_self_pow₀ h (by decide)),
    (pow_le_pow_left₀ (norm_nonneg v) (norm_le_bracket v) 2).trans
      (pow_le_pow_right₀ h (by decide))⟩

private theorem norm_fderiv_weight_times (v : Velocity) {a : ℝ} (ha : 0 ≤ a)
    (hb : a ≤ bracket v ^ 4) : ‖fderiv ℝ weight v‖ * a ≤ 3 := by
  have hv := bracket_pos v
  exact (mul_le_mul (norm_fderiv_weight v) hb ha (by positivity)).trans_eq
    (div_mul_cancel₀ _ (by positivity))

theorem norm_fderiv_weight_velocity (v : Velocity) :
    ‖fderiv ℝ (fun w : Velocity => weight w • w) v‖ ≤ 4 := by
  rw [fderiv_fun_smul (contDiff_weight.differentiable le_rfl v) differentiableAt_fun_id]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (weight_pos v).le, ContinuousLinearMap.norm_smulRight_apply]
  have ht := norm_fderiv_weight_times v (norm_nonneg v)
    ((norm_le_bracket v).trans (le_self_pow₀ (bracket_ge_one v) (by decide)))
  simp only [fderiv_id', ContinuousLinearMap.norm_id, mul_one]
  linarith [(weight_moments v).1]

theorem norm_fderiv_weight_norm_sq (v : Velocity) :
    ‖fderiv ℝ (fun w : Velocity => weight w * ‖w‖ ^ 2) v‖ ≤ 5 := by
  have hn := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  rw [fderiv_fun_mul (contDiff_weight.differentiable le_rfl v) hn.differentiableAt,
    hn.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (weight_pos v).le, Real.norm_of_nonneg (sq_nonneg _)]
  have ht := norm_fderiv_weight_times v (sq_nonneg ‖v‖)
    ((pow_le_pow_left₀ (norm_nonneg v) (norm_le_bracket v) 2).trans
      (pow_le_pow_right₀ (bracket_ge_one v) (by decide)))
  norm_num
  linarith [(weight_moments v).2.1]

end FengWangKac
