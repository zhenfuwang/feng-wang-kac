import FengWangKac.LocalLandauBasic

/-!
# Exact finite differences of the Fisher information

Apply the divergence theorem to a density times either of the two
logarithmic gradients. Their sum identifies a common scalar test for
the two Fisher integrals. Only first and second logarithmic derivatives
enter its growth estimate.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.FisherVariation

variable {f g : Velocity → ℝ} {K a G H : ℝ}

def test (f g : Velocity → ℝ) (v : Velocity) :=
  -(velocityDivergence (logGradient f) v + velocityDivergence (logGradient g) v +
    ⟪logGradient f v,logGradient g v⟫_ℝ)

theorem test_symm (f g : Velocity → ℝ) : test f g = test g f := by
  funext v
  rw [test,test,add_comm (velocityDivergence (logGradient f) v),real_inner_comm]

theorem test_self (f : Velocity → ℝ) (v : Velocity) :
    test f f v = -2 * velocityDivergence (logGradient f) v - ‖logGradient f v‖ ^ 2 := by
  rw [test,real_inner_self_eq_norm_sq]
  ring

theorem test_bound (hf : FluxBounds f G H) (hg : FluxBounds g G H) (v : Velocity) :
    ‖test f g v‖ ≤ (6 * H + G ^ 2) * bracket v ^ 2 := by
  have hb {k : Velocity → ℝ} (h : FluxBounds k G H) :
      ‖velocityDivergence (logGradient k) v‖ ≤ 3 * (H * bracket v ^ 2) := by
    rw [Real.norm_eq_abs]
    exact (velocityDivergence_le (h.diff v)).trans
      (mul_le_mul_of_nonneg_left (h.hessian v) (by norm_num))
  have hi := (norm_inner_le_norm (𝕜 := ℝ) (logGradient f v) (logGradient g v)).trans
    (mul_le_mul (hf.gradient v) (hg.gradient v) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.gradient v)))
  rw [test,norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hb hf) (hb hg))) hi).trans_eq ?_)
  ring

theorem integrable (hw : FluxWeight f K a) (hf : FluxBounds f G H) :
    Integrable (fun v => ‖logGradient f v‖ ^ 2 * f v) := by
  refine ((gaussian_integrable_velocity hw.pos).const_mul (G ^ 2 * K)).mono'
    ((hf.diff.continuous.norm.pow 2).aestronglyMeasurable.mul hw.measurable) ?_
  filter_upwards [hw.bound] with v hv
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hf.gradient v) 2) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,mul_comm (bracket v ^ 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

private theorem mixed_divergence (hw : FluxWeight f K a) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (hf : FluxBounds f G H) (hg : FluxBounds g G H) :
    Integrable (velocityDivergence (fun v => f v • logGradient g v)) ∧
      (∫ v, velocityDivergence (fun w => f w • logGradient g w) v) = 0 := by
  have hx : Differentiable ℝ (fun v => f v • logGradient g v) := hd.smul hg.diff
  have hi := gaussian_integrable_velocity hw.pos
  have hG := hg.gradient_nonneg
  have hH := hg.hessian_nonneg
  refine integral_velocityDivergence hx ?_ ?_
  · refine (hi.const_mul (G * K)).mono' hx.continuous.aestronglyMeasurable ?_
    filter_upwards [hw.bound] with v hv
    rw [norm_smul,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hg.gradient v) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0:ℕ)))
        (norm_nonneg _)).trans hv) hG
  · refine (hi.const_mul ((H + G ^ 2) * K)).mono'
      (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards [hw.bound] with v hv
    have hdf : ‖fderiv ℝ f v‖ ≤ ‖f v‖ * (G * bracket v) := by
      have h : ‖gradient f v‖ = ‖fderiv ℝ f v‖ := (toDual ℝ Velocity).symm.norm_map _
      rw [← h,gradient_eq_density_smul_logGradient hd hp,norm_smul]
      exact mul_le_mul_of_nonneg_left (hf.gradient v) (norm_nonneg _)
    rw [norm_norm,fderiv_fun_smul (hd v) (hg.diff v)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hg.hessian v) (norm_nonneg _))
      (mul_le_mul hdf (hg.gradient v) (norm_nonneg _) ((norm_nonneg _).trans hdf))).trans ?_
    rw [mul_assoc (H + _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ H + G ^ 2))
    exact le_of_eq (by ring)

theorem pairing (hw : FluxWeight f K a) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (hf : FluxBounds f G H) (hg : FluxBounds g G H) :
    Integrable (fun v => test f g v * f v) ∧
      (∫ v, test f g v * f v) = ∫ v, ‖logGradient f v‖ ^ 2 * f v := by
  obtain ⟨hi,hz⟩ := mixed_divergence hw hd hp hf hg
  obtain ⟨hj,hy⟩ := mixed_divergence hw hd hp hf hf
  have hF := integrable hw hf
  have he : (fun v => test f g v * f v) = fun v =>
      ‖logGradient f v‖ ^ 2 * f v - (velocityDivergence (fun w => f w • logGradient g w) v +
        velocityDivergence (fun w => f w • logGradient f w) v) := by
    funext v
    rw [test,velocityDivergence_smul (hd v) (hg.diff v),velocityDivergence_smul (hd v) (hf.diff v),
      gradient_eq_density_smul_logGradient hd hp,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  rw [he,integral_sub hF (hi.add'' hj),integral_add hi hj,hz,hy,add_zero,sub_zero]
  exact ⟨hF.sub (hi.add hj),rfl⟩

theorem difference (hw : FluxWeight f K a) (hw' : FluxWeight g K a)
    (hd : Differentiable ℝ f) (hd' : Differentiable ℝ g)
    (hp : ∀ v, 0 < f v) (hp' : ∀ v, 0 < g v) (hf : FluxBounds f G H) (hg : FluxBounds g G H) :
    Integrable (fun v => test f g v * (f v - g v)) ∧
    (∫ v, test f g v * (f v - g v)) =
      (∫ v, ‖logGradient f v‖ ^ 2 * f v) - ∫ v, ‖logGradient g v‖ ^ 2 * g v := by
  obtain ⟨hi,he⟩ := pairing hw hd hp hf hg
  obtain ⟨hj,hj'⟩ := pairing hw' hd' hp' hg hf
  rw [test_symm g f] at hj hj'
  simp only [mul_sub,integral_sub hi hj,he,hj']
  exact ⟨hi.sub hj,trivial⟩

end FengWangKac.FisherVariation
