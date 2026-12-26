import FengWangKac.GroundStateBasic

/-!
# Gaussian integration by parts for the weighted distance

Taking the divergence of v times the squared deviation, including the
Maxwellian in the test field, trades the quadratic velocity weight for
an ordinary squared deviation and a Dirichlet integral.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.GroundState

variable {g : Velocity → ℝ}

private theorem deviation_diff (hd : Differentiable ℝ g) :
    Differentiable ℝ (deviation g) :=
  ((hd.sub_const 1).pow 2).mul (maxwellian_smooth.differentiable le_rfl)

private theorem deviation_gradient (hd : Differentiable ℝ g) (v : Velocity) :
    gradient (deviation g) v =
      (2 * (g v - 1) * maxwellian v) • gradient g v - deviation g v • v := by
  let z := fun w => g w - 1
  have hz : DifferentiableAt ℝ z v := (hd v).sub_const _
  have he : gradient z v = gradient g v := by rw [gradient, gradient, fderiv_sub_const]
  have hM := maxwellian_smooth.differentiable le_rfl v
  have he' : deviation g = fun w => z w * z w * maxwellian w := by
    funext w
    rw [deviation, sq]
  rw [he', velocity_gradient_mul (hz.fun_mul hz) hM, velocity_gradient_mul hz hz, he,
    maxwellian_gradient]
  unfold z
  module

private theorem divergence_id (v : Velocity) :
    velocityDivergence (fun w => w) v = 3 := by
  have h (k : Fin 3) : gradient (fun w : Velocity => w k) v k = 1 := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) k
    have he : fderiv ℝ (fun w : Velocity => w k) v = P := P.hasFDerivAt.fderiv
    have hi := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient (fun w : Velocity => w k) v)
    rw [gradient,he] at hi ⊢
    simpa [toDual_symm_apply,P] using hi.symm
  simp [velocityDivergence,h]

private theorem drift_pointwise (hd : Differentiable ℝ g) (v : Velocity) :
    bracket v ^ 2 * deviation g v ≤ 7 * deviation g v + 4 * dirichlet g v -
      2 * velocityDivergence (fun w => deviation g w • w) v := by
  rw [velocityDivergence_smul (deviation_diff hd v) differentiableAt_fun_id,
    divergence_id, deviation_gradient hd, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, bracket_sq]
  have hh := mul_nonneg (maxwellian_pos v).le (sq_nonneg ‖(g v - 1) • v - (2 : ℝ) • gradient g v‖)
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (gradient g v) v] at hh
  unfold deviation dirichlet
  linarith only [hh]

private theorem drift_derivative (hd : Differentiable ℝ g) (v : Velocity) :
    ‖fderiv ℝ (fun w => deviation g w • w) v‖ ≤
      2 * (bracket v ^ 2 * deviation g v) + dirichlet g v := by
  rw [fderiv_fun_smul (deviation_diff hd v) differentiableAt_fun_id]
  apply (norm_add_le _ _).trans
  have he : ‖gradient (deviation g) v‖ = ‖fderiv ℝ (deviation g) v‖ :=
    (toDual ℝ Velocity).symm.norm_map _
  rw [norm_smul, Real.norm_of_nonneg (deviation_nonneg g v),
    ContinuousLinearMap.norm_smulRight_apply, fderiv_id', ContinuousLinearMap.norm_id, mul_one,
    ← he, deviation_gradient hd, bracket_sq]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg v))).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (deviation_nonneg g v), Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos (maxwellian_pos v), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := mul_nonneg (maxwellian_pos v).le
    (sq_nonneg (|g v - 1| * ‖v‖ - ‖gradient g v‖))
  rw [sub_sq, mul_pow, sq_abs] at hh
  have hn := deviation_nonneg g v
  unfold deviation dirichlet at *
  linarith only [hh,hn]

theorem weighted_deviation (hd : Differentiable ℝ g) (hi : Integrable (deviation g))
    (hw : Integrable (fun v => bracket v ^ 2 * deviation g v))
    (hD : Integrable (dirichlet g)) :
    (∫ v, bracket v ^ 2 * deviation g v) ≤
      7 * (∫ v, deviation g v) + 4 * (∫ v, dirichlet g v) := by
  have hx : Differentiable ℝ (fun w => deviation g w • w) := (deviation_diff hd).smul differentiable_id
  have h₁ : Integrable (fun w => deviation g w • w) := by
    refine hw.mono' hx.continuous.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_smul, Real.norm_of_nonneg (deviation_nonneg g v), mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_le_bracket v).trans
      (le_self_pow₀ (bracket_ge_one v) (by decide))) (deviation_nonneg g v)
  have h₂ : Integrable (fun v => ‖fderiv ℝ (fun w => deviation g w • w) v‖) := by
    refine ((hw.const_mul 2).add hD).mono' (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_norm]
    exact drift_derivative hd v
  obtain ⟨hdiv,hz⟩ := integral_velocityDivergence hx h₁ h₂
  have h₃ := hi.const_mul (7 : ℝ)
  have h₄ := hD.const_mul (4 : ℝ)
  have h₅ := hdiv.const_mul (2 : ℝ)
  apply (integral_mono hw ((h₃.add'' h₄).sub' h₅) (drift_pointwise hd)).trans_eq
  rw [integral_sub (h₃.add'' h₄) h₅, integral_add h₃ h₄, integral_const_mul,
    integral_const_mul, integral_const_mul, hz, mul_zero, sub_zero]

end FengWangKac.GroundState
