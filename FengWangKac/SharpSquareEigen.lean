import FengWangKac.SharpSquareNormal

/-! # Directional second moments from the eigenvalues of the exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}
open Lower InnerProductSpace
variable {A : Velocity →L[ℝ] Velocity} {a : ℝ}

theorem normal_smooth (A : Velocity →L[ℝ] Velocity) : ContDiff ℝ ∞ (normal A) :=
  (quad_smooth A).exp.div_const _

theorem normal_direction (hs : Lower.Symmetric A) (he : A e = a • e) (v : Velocity) :
    fderiv ℝ (normal A) v e = 2 * a * ⟪e,v⟫_ℝ * normal A v := by
  have hh := ((quad_smooth A).differentiable (by simp) v).hasFDerivAt
  have hd : fderiv ℝ (quad A) v e = 2 * (a * ⟪e,v⟫_ℝ) := by
    have h := congrArg (fun w : Velocity => ⟪w,e⟫_ℝ) (hs.gradient_eq v)
    simp only [gradient,toDual_symm_apply,real_inner_smul_left,hs v e,he,
      real_inner_smul_right] at h
    rw [real_inner_comm]
    exact h
  have hd' := hh.exp.const_mul (partition A)⁻¹
  rw [show normal A = fun w => (partition A)⁻¹ * exp (quad A w) from
    funext fun w => div_eq_inv_mul _ _,hd'.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,hd]
  ring

theorem Negative.eigenvalue (h : Negative A) (hs : Lower.Symmetric A)
    (he : A e = a • e) (hn : ‖e‖ = 1) (ha : a < 0) :
    directional (normal A) e = (-2*a)⁻¹ := by
  have hi := h.moment e
  have hp := h.density
  have hlin : Integrable (fun v => ⟪e,v⟫_ℝ * normal A v) := by
    refine (hi.add hp.integrable).mono' ((continuous_const.inner (𝕜 := ℝ)
      continuous_id).mul (normal_smooth A).continuous).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hp.pos v)]
    have hh : |⟪e,v⟫_ℝ| ≤ ⟪e,v⟫_ℝ ^ 2 + 1 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|⟪e,v⟫_ℝ| - 1)]
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hh (hp.pos v).le
  have hd (v) : ⟪e,v⟫_ℝ * fderiv ℝ (normal A) v e =
      2*a * (⟪e,v⟫_ℝ ^ 2 * normal A v) := by
    rw [normal_direction hs he]
    ring
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := innerSL ℝ e) (g := normal A) (v := e)
    (by simp only [ContinuousLinearMap.fderiv]; exact hp.integrable.const_mul _)
    (by simp only [innerSL_apply,hd]; exact hi.const_mul _)
    hlin (innerSL ℝ e).differentiable ((normal_smooth A).differentiable (by simp))
  simp only [ContinuousLinearMap.fderiv,innerSL_apply,hd,real_inner_self_eq_norm_sq,
    integral_const_mul,hp.mass,hn,one_pow,one_mul] at hh
  have hne : -2*a ≠ 0 := ne_of_gt (mul_pos_of_neg_of_neg (by norm_num) ha)
  apply mul_right_injective₀ hne
  dsimp only
  rw [mul_inv_cancel₀ hne,directional]
  linarith only [hh]

end FengWangKac.Sharp.Square
