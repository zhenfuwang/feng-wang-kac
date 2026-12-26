import FengWangKac.SmoothProfileKernel

/-!
# First derivatives of the smoothed functions

Integrating by parts on the fixed support of the bump moves one spatial
derivative onto a continuously differentiable function. In particular, the
gradient of a smoothed logarithm is the average of the original score.
-/

noncomputable section
open MeasureTheory Real Filter Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.SmoothProfile

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Velocity → E}

theorem average_derivative (hg : ContDiff ℝ 1 g) (n : ℕ) (v p : Velocity) :
    fderiv ℝ (average n g) v p = average n (fun z => fderiv ℝ g z p) v := by
  let T := fun y : Velocity => v - radius n • y
  let q := (radius n)⁻¹ • p
  have hT : ContDiff ℝ 1 T := contDiff_const.sub (contDiff_const.smul contDiff_id)
  have hc := hg.comp hT
  have hd (y) : fderiv ℝ (g ∘ T) y q = -fderiv ℝ g (T y) p := by
    have ha := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (radius n)).const_sub v
    have ha' := ((hg.differentiable le_rfl (T y)).hasFDerivAt.comp y ha)
    rw [ha'.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,q,
      smul_inv_smul₀ (radius_pos n).ne',map_neg]
  have hj : Integrable (fun y => kernel y • fderiv ℝ (g ∘ T) y q) :=
    (smooth.continuous.smul ((hc.continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
      compact.smul_right
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := kernel) (g := g ∘ T) (v := q) (kernel_integrable hg.continuous n v q) hj
    (average_integrable hg.continuous n v) (smooth.differentiable (by simp))
    (hc.differentiable le_rfl)
  simp_rw [hd,smul_neg,integral_neg,neg_inj] at he
  rw [kernel_derivative hg.continuous]
  exact he.symm

theorem gradient_average {h : Velocity → ℝ} (hh : ContDiff ℝ 1 h) (n : ℕ) :
    gradient (average n h) = average n (gradient h) := by
  have hc : Continuous (gradient h) :=
    (toDual ℝ Velocity).symm.continuous.comp (hh.continuous_fderiv le_rfl)
  funext v
  apply ext_inner_left ℝ
  intro p
  rw [real_inner_comm _ p, gradient, toDual_symm_apply, average_derivative hh]
  have he : ⟪p, average n (gradient h) v⟫_ℝ =
      ∫ y, ⟪p, kernel y • gradient h (v - radius n • y)⟫_ℝ :=
    ((innerSL ℝ p).integral_comp_comm (average_integrable hc n v)).symm
  rw [he,average]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [real_inner_smul_right,real_inner_comm _ p,gradient,toDual_symm_apply,smul_eq_mul]

variable [CompleteSpace E]

theorem average_const (n : ℕ) (c : E) (v : Velocity) : average n (fun _ => c) v = c := by
  rw [average,integral_smul_const,mass,one_smul]

theorem average_dist_le (hg : Continuous g) (n : ℕ) (v : Velocity) (c : E) (C : ℝ)
    (hb : ∀ y : Velocity, ‖y‖ ≤ 1 → ‖g (v - radius n • y) - c‖ ≤ C) :
    ‖average n g v - c‖ ≤ C := by
  have hi := average_integrable hg n v
  have hj := integrable.smul_const c
  have he : (∫ y, kernel y • c) = c := average_const n c v
  refine le_trans ?_ (show (∫ y, kernel y * C) ≤ C by rw [integral_mul_const,mass,one_mul])
  rw [average,← he,← integral_sub hi hj]
  refine norm_integral_le_of_norm_le (integrable.mul_const C) ?_
  filter_upwards with y
  by_cases hy : kernel y = 0
  · simp [hy]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (nonneg y)]
  exact mul_le_mul_of_nonneg_left (hb y (support y (subset_tsupport _ hy))) (nonneg y)

theorem average_limit (hg : Continuous g) (v : Velocity) :
    Tendsto (fun n => average n g v) atTop (𝓝 (g v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := v)) (ε/2) (half_pos hε)
  filter_upwards [radius_limit.eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (average_dist_le hg n v _ (ε/2) ?_) (half_lt_self hε)
  intro y hy
  rw [← dist_eq_norm]
  exact (hc (by rw [dist_eq_norm]; exact (shift_le n v y hy).trans_lt hn)).le

end FengWangKac.SmoothProfile
