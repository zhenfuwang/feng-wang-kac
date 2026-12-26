import FengWangKac.ShortHeatFlux

/-!
# Integrable majorants on closed positive time intervals

All constants in this step may depend on the lower time endpoint and
the initial density. This justifies integration by parts and the chain
rule without placing these constants in the final estimate.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ShortHeat

variable {s a T α C : ℝ} {g : Velocity → ℝ} {x : Velocity}

def bound (a α T : ℝ) (x : Velocity) := bracket x ^ 6 * envelope a α T x

theorem bound_integrable (_ha : 0 < a) (hα : 0 < α) (hT : 0 < T) :
    Integrable (bound a α T) :=
  MomentGrowth.gaussian_power 6 _ (decay_pos hα (mul_pos zero_lt_two hT))

theorem weight_le (x : Velocity) : weight x ≤ bracket x ^ 6 :=
  pow_le_pow_right₀ (bracket_ge_one x) (by decide : 4 ≤ 6)

theorem multiplier_bound (hl : |log (flow g s x) + 1| ≤ C * bracket x ^ 2) :
    ‖multiplier g s x‖ ≤ C * bracket x ^ 6 := by
  rw [multiplier,norm_mul,Real.norm_of_nonneg (weight_pos x).le,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hl (weight_pos x).le).trans_eq (by unfold weight; ring)

theorem Admissible.gradient_cost (h : Admissible α g) (hs : 0 < s) (x : Velocity) :
    ‖gradient (multiplier g s) x‖ * ‖gradient (flow g s) x‖ ≤
      weightedFisher g s x + 4 * ‖multiplier g s x‖ * ‖gradient (flow g s) x‖ := by
  rw [h.gradient_multiplier hs]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_smul,norm_smul,norm_smul, Real.norm_of_nonneg (weight_pos x).le,
    Real.norm_of_nonneg (inv_nonneg.mpr (h.flow_pos hs x).le),add_mul,weightedFisher_eq, fisher]
  refine add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [multiplier,norm_mul,Real.norm_of_nonneg (weight_pos x).le]
  exact (mul_le_mul_of_nonneg_left (weight_gradient x) (norm_nonneg _)).trans_eq (by ring)

theorem Admissible.transport_derivative (h : Admissible α g) (hs : 0 < s) (x : Velocity) :
    ‖fderiv ℝ (transport g s) x‖ ≤
      ‖multiplier g s x‖ * ‖fderiv ℝ (gradient (flow g s)) x‖ +
      (weightedFisher g s x + 4 * ‖multiplier g s x‖ * ‖gradient (flow g s) x‖) := by
  unfold transport
  rw [fderiv_fun_smul (h.multiplier_diff hs x) (gradient_space h.integrable hs x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
  have he : ‖gradient (multiplier g s) x‖ = ‖fderiv ℝ (multiplier g s) x‖ :=
    (toDual ℝ Velocity).symm.norm_map _
  exact add_le_add le_rfl (he ▸ h.gradient_cost hs x)

theorem weightedFisher_bound (_ha : 0 < a) (h : Admissible α g) (hs : 0 < s)
    (hb : Bounds g s x (envelope a α T x)) :
    ‖weightedFisher g s x‖ ≤ bound a α T x := by
  have hn : 0 ≤ fisher g s x := div_nonneg (sq_nonneg _) (h.flow_pos hs x).le
  rw [weightedFisher_eq,Real.norm_of_nonneg (mul_nonneg (weight_pos x).le hn)]
  exact mul_le_mul (weight_le x) hb.info hn (pow_nonneg (bracket_pos x).le _)

theorem entropyRate_bound (hl : |log (flow g s x) + 1| ≤ C * bracket x ^ 2)
    (hb : Bounds g s x (envelope a α T x)) :
    ‖entropyRate g s x‖ ≤ C * bound a α T x := by
  rw [entropyRate,norm_mul,bound,← mul_assoc]
  exact mul_le_mul (multiplier_bound hl) hb.time (norm_nonneg _)
    ((norm_nonneg _).trans (multiplier_bound hl))

theorem Admissible.transport_integral (h : Admissible α g) (hα : 0 < α) (hs : 0 < s) :
    Integrable (velocityDivergence (transport g s)) ∧
    (∫ x, velocityDivergence (transport g s) x) = 0 := by
  obtain ⟨C,_,hl⟩ := h.log_bound hα hs (le_refl s)
  have hi := bound_integrable hs hα hs
  have hb (x : Velocity) := h.estimates hα hs (show s ∈ Icc s s from ⟨le_rfl,le_rfl⟩) x
  have hu (x : Velocity) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ envelope s α s x) :
      ‖multiplier g s x‖ * r ≤ C * bound s α s x := by
    have hm := multiplier_bound (hl s ⟨le_rfl,le_rfl⟩ x)
    rw [bound,← mul_assoc]
    exact mul_le_mul hm hr' hr ((norm_nonneg _).trans hm)
  refine integral_velocityDivergence (h.transport_diff hs) ?_ ?_
  · refine (hi.const_mul C).mono' (h.transport_diff hs).continuous.aestronglyMeasurable ?_
    filter_upwards with x
    rw [transport,norm_smul]
    exact hu x (norm_nonneg _) (hb x).grad
  · refine (hi.const_mul (5*C+1)).mono' (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_norm]
    have hf := (le_abs_self _).trans (show |weightedFisher g s x| ≤ bound s α s x from weightedFisher_bound hs h hs (hb x))
    linarith only [h.transport_derivative hs x,hu x (norm_nonneg _) (hb x).grad,
      hu x (norm_nonneg _) (hb x).hess,hf]

end FengWangKac.ShortHeat
