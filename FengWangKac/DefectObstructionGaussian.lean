import FengWangKac.DefectObstructionKernel
import FengWangKac.FluxSplit
import FengWangKac.ContinuumCentering

/-!
# A normalized anisotropic Gaussian for the collision example

The eigenvalues of the precision matrix are 2, 4/5 and 4/5.
Integration by parts gives variances 1/2, 5/4 and 5/4.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace FengWangKac.DefectObstruction

def quadratic (v : Velocity) : ℝ := -(2/5) * ‖v‖ ^ 2 - (3/5) * ⟪v,axis⟫_ℝ ^ 2

private theorem quad_le (v : Velocity) : quadratic v ≤ -(2/5) * ‖v‖ ^ 2 :=
  sub_le_self _ (by positivity)

private theorem quad_ge (v : Velocity) : -‖v‖ ^ 2 ≤ quadratic v := by
  have h := abs_real_inner_le_norm v axis
  rw [norm_axis,mul_one] at h
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  unfold quadratic
  linarith

private theorem quadratic_smooth : ContDiff ℝ ∞ quadratic := by
  unfold quadratic
  exact (contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub
    (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_const).pow 2))

def normalization := ∫ v, exp (quadratic v)

theorem normalization_pos : 0 < normalization := by
  have hi : Integrable (fun v => exp (quadratic v)) := by
    refine (gaussian_integrable_velocity (by norm_num : (0 : ℝ) < 2/5)).mono'
      quadratic_smooth.exp.continuous.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (quad_le v)
  have hp : ∀ᵐ v ∂volume, 0 ≤ exp (quadratic v) := ae_of_all _ fun _ => (exp_pos _).le
  refine (integral_nonneg_of_ae hp).lt_of_ne ?_
  intro hz
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae hp hi).mp hz.symm).exists
  exact (exp_pos _).ne' hx

def gaussian (v : Velocity) := exp (quadratic v) / normalization

theorem gaussian_pos (v) : 0 < gaussian v := div_pos (exp_pos _) normalization_pos

theorem gaussian_mass : (∫ v, gaussian v) = 1 := by
  unfold gaussian
  rw [integral_div]
  exact div_self normalization_pos.ne'

theorem gaussian_smooth : ContDiff ℝ ∞ gaussian :=
  quadratic_smooth.exp.div_const _

theorem log_gaussian (v) : logDensity gaussian v = quadratic v - log normalization := by
  rw [logDensity,gaussian,log_div (exp_pos _).ne' normalization_pos.ne',log_exp]

theorem gaussian_score : logGradient gaussian = score (4/5) (6/5) := by
  have hlog : logDensity gaussian = fun v => quadratic v - log normalization :=
    funext log_gaussian
  funext v
  apply ext_inner_right ℝ
  intro w
  have hd := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hi : HasFDerivAt (fun z => ⟪z,axis⟫_ℝ) (toDual ℝ Velocity axis) v := by
    simpa only [real_inner_comm axis, toDual_apply] using
      (toDual ℝ Velocity axis).hasFDerivAt (x := v)
  have he := (((hd.const_mul (-(2/5))).sub
    ((hi.pow 2).const_mul (3/5))).sub_const (log normalization))
  change HasFDerivAt (fun x => quadratic x - log normalization) _ v at he
  rw [logGradient, hlog, gradient, toDual_symm_apply, he.fderiv, score]
  simp only [two_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, innerSL_apply, toDual_apply, smul_eq_mul, inner_add_left,
    real_inner_smul_left]
  norm_num
  ring

private def precision : Velocity →L[ℝ] Velocity :=
  (-(4/5:ℝ)) • ContinuousLinearMap.id ℝ Velocity +
    (-(6/5:ℝ)) • (toDual ℝ Velocity axis).smulRight axis

private theorem score_linear : logGradient gaussian = precision := by
  rw [gaussian_score]
  funext v
  simp only [score, precision, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, toDual_apply,
    real_inner_comm axis, smul_smul]

theorem gaussian_flux_weight : ∃ K a, FluxWeight gaussian K a := by
  refine ⟨_,_,FluxWeight.of_gaussian gaussian_smooth.continuous.aestronglyMeasurable
    (inv_pos.mpr normalization_pos).le (by norm_num : (0:ℝ) < 2/15) ?_⟩
  filter_upwards with v
  rw [Real.norm_of_nonneg (gaussian_pos v).le, gaussian, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    rw [show 3 * (2/15:ℝ) = 2/5 by norm_num]; exact quad_le _)) (inv_pos.mpr normalization_pos).le

theorem gaussian_bracket : Integrable (fun v => gaussian v * bracket v ^ 2) := by
  obtain ⟨K,a,h⟩ := gaussian_flux_weight
  refine ((gaussian_integrable_velocity h.pos).const_mul K).mono'
    (gaussian_smooth.continuous.mul (by unfold bracket; fun_prop)).aestronglyMeasurable ?_
  filter_upwards [h.bound] with v hv
  simpa only [norm_mul, norm_pow, Real.norm_of_nonneg (bracket_pos v).le] using hv

private theorem gaussian_momentum_int : Integrable (fun v => gaussian v • v) := by
  refine gaussian_bracket.mono' (gaussian_smooth.continuous.smul continuous_id).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_smul, Real.norm_of_nonneg (gaussian_pos v).le]
  exact mul_le_mul_of_nonneg_left ((norm_le_bracket v).trans
    (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0:ℕ)))) (gaussian_pos v).le

private theorem gaussian_momentum : (∫ v, gaussian v • v) = 0 := by
  have he (v) : gaussian (-v) = gaussian v := by
    simp [gaussian, quadratic, inner_neg_left]
  have hh := integral_neg_eq_self (μ := volume) (fun v => gaussian v • v)
  simp only [he, smul_neg, integral_neg] at hh
  ext i
  have hi := congrArg (fun x : Velocity => x i) hh
  simp only [PiLp.neg_apply] at hi
  simp only [PiLp.zero_apply]
  linarith only [hi]

private def rate (i : Fin 3) : ℝ := if i = 0 then 2 else 4/5

private theorem directional (v : Velocity) (i : Fin 3) :
    fderiv ℝ gaussian v (EuclideanSpace.single i 1) = -rate i * v i * gaussian v := by
  have hh := EuclideanSpace.inner_single_right i (1 : ℝ) (gradient gaussian v)
  rw [gradient,toDual_symm_apply] at hh
  change fderiv ℝ gaussian v (EuclideanSpace.single i 1) = _ at hh
  simp only [one_mul] at hh
  change fderiv ℝ gaussian v (EuclideanSpace.single i 1) = gradient gaussian v i at hh
  rw [hh]
  rw [gradient_eq_density_smul_logGradient
    (gaussian_smooth.differentiable (by simp)) gaussian_pos, gaussian_score, score,
    axis, EuclideanSpace.inner_single_right]
  by_cases h : i = 0
  · subst i
    simp [rate]
    ring
  · simp [rate, h]
    ring

private theorem second (i : Fin 3) :
    Integrable (fun v : Velocity => v i ^ 2 * gaussian v) ∧
    (∫ v : Velocity, v i ^ 2 * gaussian v) = (rate i)⁻¹ := by
  have hi : Integrable (fun v : Velocity => v i ^ 2 * gaussian v) := by
    refine gaussian_bracket.mono' ((PiLp.continuous_apply 2 _ i).pow 2 |>.mul
      gaussian_smooth.continuous).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (gaussian_pos v).le, mul_comm, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((PiLp.norm_apply_le v i).trans (norm_le_bracket _)) 2) (gaussian_pos v).le
  refine ⟨hi,?_⟩
  have h₀ : Integrable gaussian := Integrable.of_integral_ne_zero (gaussian_mass.trans_ne one_ne_zero)
  have h₁ : Integrable (fun v : Velocity => v i * gaussian v) := by
    simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).integrable_comp gaussian_momentum_int
  let E := EuclideanSpace.single i (1:ℝ)
  have hd (v : Velocity) : fderiv ℝ (fun x : Velocity => x i) v E = 1 := by
    rw [show fderiv ℝ (fun x : Velocity => x i) v = EuclideanSpace.proj (𝕜 := ℝ) i from
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv]
    simp [E]
  have hd' (v : Velocity) : v i * fderiv ℝ gaussian v E = -rate i * (v i ^ 2 * gaussian v) := by
    rw [directional]
    ring
  have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun x : Velocity => x i) (g := gaussian) (v := E) (μ := volume)
    (by simpa only [hd,one_mul] using h₀)
    (by simp_rw [hd']; exact hi.const_mul _)
    h₁ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
    (gaussian_smooth.differentiable (by simp))
  simp only [hd, hd', integral_const_mul, one_mul, gaussian_mass] at heq
  have hr : 0 < rate i := by unfold rate; split <;> norm_num
  apply (mul_right_injective₀ hr.ne')
  dsimp only
  rw [mul_inv_cancel₀ hr.ne']
  linarith only [heq]

theorem gaussian_energy : (∫ v, ‖v‖ ^ 2 * gaussian v) = 3 := by
  have he (v : Velocity) : ‖v‖ ^ 2 * gaussian v = ∑ i, v i ^ 2 * gaussian v := by
    rw [← Finset.sum_mul, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,sq]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => (second i).1)]
  simp_rw [fun i => (second i).2]
  norm_num [Fin.sum_univ_succ, rate]


private theorem gaussian_entropy : Integrable (fun v => gaussian v * log (gaussian v)) := by
  have hc := gaussian_smooth.continuous
  refine (gaussian_bracket.const_mul (1 + |log normalization|)).mono'
    (hc.mul (hc.log fun v => (gaussian_pos v).ne')).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_mul, Real.norm_of_nonneg (gaussian_pos v).le, Real.norm_eq_abs,
    mul_left_comm (1 + |log normalization|)]
  apply mul_le_mul_of_nonneg_left _ (gaussian_pos v).le
  change |logDensity gaussian v| ≤ _
  rw [log_gaussian, bracket_sq]
  have he := quad_le v
  have hl := quad_ge v
  have h := abs_nonneg (log normalization)
  have hp := mul_nonneg h (sq_nonneg ‖v‖)
  exact abs_le.mpr ⟨by linarith [le_abs_self (log normalization)],
    by linarith [neg_le_abs (log normalization),sq_nonneg ‖v‖]⟩

/-- The reference really is admissible initial data, including all three normalizations. -/
theorem gaussian_initial : ∃ a : InitialBounds, InitialDensity a gaussian := by
  let L := max 3 (normalization⁻¹)
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left (3:ℝ) _)
  let G := ‖precision‖ + 1
  have hG : 0 < G := by unfold G; positivity
  let a : InitialBounds := ⟨∫ v, gaussian v * log (gaussian v),
    ∫ v, ‖logGradient gaussian v‖ ^ 2 * gaussian v, L,G,G,hL,hG,hG⟩
  have hd : Differentiable ℝ (logGradient gaussian) := by
    rw [score_linear]
    exact precision.differentiable
  have hg (v) : ‖logGradient gaussian v‖ ≤ G * bracket v := by
    rw [score_linear]
    exact (precision.le_opNorm _).trans (mul_le_mul
      (le_add_of_nonneg_right zero_le_one) (norm_le_bracket _) (norm_nonneg _) hG.le)
  refine ⟨a,gaussian_smooth.continuous,fun v => (gaussian_pos v).le,gaussian_mass,
    gaussian_momentum_int,gaussian_momentum,gaussian_energy,gaussian_entropy,rfl,?_,rfl,?_,
    (gaussian_smooth.differentiable (by simp)).log (fun v => (gaussian_pos v).ne'),
    hd,hg,?_⟩
  · refine (gaussian_bracket.const_mul (G ^ 2)).mono'
      ((hd.continuous.norm.pow 2).mul gaussian_smooth.continuous).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussian_pos v).le)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg v) 2)
      (gaussian_pos v).le).trans_eq (by ring)
  · intro v
    change gaussian v ≤ L * exp (-‖v‖ ^ 2 / L)
    rw [gaussian, div_eq_inv_mul]
    refine mul_le_mul (le_max_right _ _) (exp_le_exp.mpr ((quad_le v).trans ?_))
      (exp_pos _).le hL.le
    rw [le_div_iff₀ hL]
    have hl : 3 ≤ L := le_max_left _ _
    nlinarith [sq_nonneg ‖v‖, mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖)]
  · intro v
    rw [logHessian, score_linear, precision.hasFDerivAt.fderiv]
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right hG.le (one_le_pow₀ (bracket_ge_one _)))

end FengWangKac.DefectObstruction
