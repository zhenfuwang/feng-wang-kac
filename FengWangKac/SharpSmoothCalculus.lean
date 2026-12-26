import FengWangKac.SharpSmoothKernel

/-!
# First derivatives of the smoothed functions

Integrating by parts on the fixed support of the bump moves one spatial
derivative onto a continuously differentiable function. In particular, the
gradient of a smoothed density is the average of its original gradient.
-/

noncomputable section
open MeasureTheory Real Filter Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp

variable {r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Velocity → E}

theorem smooth_derivative (hg : ContDiff ℝ 1 g) (hr : 0 < r) (v p : Velocity) :
    fderiv ℝ (smooth r g) v p = smooth r (fun z => fderiv ℝ g z p) v := by
  let T := fun y : Velocity => v - r • y
  let q := r⁻¹ • p
  have hT : ContDiff ℝ 1 T := contDiff_const.sub (contDiff_const.smul contDiff_id)
  have hc := hg.comp hT
  have hd (y) : fderiv ℝ (g ∘ T) y q = -fderiv ℝ g (T y) p := by
    have ha := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (r)).const_sub v
    have ha' := ((hg.differentiable le_rfl (T y)).hasFDerivAt.comp y ha)
    rw [ha'.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,q,
      smul_inv_smul₀ hr.ne',map_neg]
  have hj : Integrable (fun y => kernel y • fderiv ℝ (g ∘ T) y q) :=
    (kernel_smooth.continuous.smul ((hc.continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
      kernel_compact.smul_right
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := kernel) (g := g ∘ T) (v := q) (kernel_derivative_integrable hg.continuous r v q) hj
    (smooth_integrable hg.continuous r v) (kernel_smooth.differentiable (by simp))
    (hc.differentiable le_rfl)
  simp_rw [hd,smul_neg,integral_neg,neg_inj] at he
  rw [kernel_derivative hg.continuous hr]
  exact he.symm

theorem gradient_smooth {h : Velocity → ℝ} (hh : ContDiff ℝ 1 h) (hr : 0 < r) :
    gradient (smooth r h) = smooth r (gradient h) := by
  have hc : Continuous (gradient h) :=
    (toDual ℝ Velocity).symm.continuous.comp (hh.continuous_fderiv le_rfl)
  funext v
  apply ext_inner_left ℝ
  intro p
  rw [real_inner_comm _ p, gradient, toDual_symm_apply, smooth_derivative hh hr]
  have he : ⟪p, smooth r (gradient h) v⟫_ℝ =
      ∫ y, ⟪p, kernel y • gradient h (v - r • y)⟫_ℝ :=
    ((innerSL ℝ p).integral_comp_comm (smooth_integrable hc r v)).symm
  rw [he,smooth]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [real_inner_smul_right,real_inner_comm _ p,gradient,toDual_symm_apply,smul_eq_mul]

variable [CompleteSpace E]

theorem smooth_const (r : ℝ) (c : E) (v : Velocity) : smooth r (fun _ => c) v = c := by
  rw [smooth,integral_smul_const,kernel_mass,one_smul]

theorem smooth_dist_le (hg : Continuous g) (r : ℝ) (v : Velocity) (c : E) (C : ℝ)
    (hb : ∀ y : Velocity, ‖y‖ ≤ 1 → ‖g (v - r • y) - c‖ ≤ C) :
    ‖smooth r g v - c‖ ≤ C := by
  have hi := smooth_integrable hg r v
  have hj := kernel_integrable.smul_const c
  have he : (∫ y, kernel y • c) = c := smooth_const r c v
  refine le_trans ?_ (show (∫ y, kernel y * C) ≤ C by rw [integral_mul_const,kernel_mass,one_mul])
  rw [smooth,← he,← integral_sub hi hj]
  refine norm_integral_le_of_norm_le (kernel_integrable.mul_const C) ?_
  filter_upwards with y
  by_cases hy : kernel y = 0
  · simp [hy]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (kernel_nonneg y)]
  exact mul_le_mul_of_nonneg_left (hb y (kernel_support y (subset_tsupport _ hy))) (kernel_nonneg y)

end FengWangKac.Sharp
