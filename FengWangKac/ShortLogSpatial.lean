import FengWangKac.ShortLogControl
import FengWangKac.ShortHeatFlux

/-!
# A spatial estimate for the logarithm against heat-regularized data

The heat scale may increase, stay fixed, or decrease. Only its speed
enters the pointwise estimate. The constants used for integrability
are absent from the resulting lower bound.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ShortLog

open ShortHeat

variable {f g : Velocity → ℝ} {M α s a T c C b : ℝ}

def rate (f g : Velocity → ℝ) (s b : ℝ) (v : Velocity) :=
  meanDefect f v * flow g s v +
    b * (logDensity f v * velocityDivergence (gradient (flow g s)) v)

def productBound (a α T M : ℝ) (v : Velocity) :=
  M * bracket v ^ 2 * envelope a α T v

theorem product_integrable (M : ℝ) (hα : 0 < α) (hT : 0 < T) (a : ℝ) :
    Integrable (productBound a α T M) := by
  unfold productBound envelope
  simp_rw [mul_assoc M]
  exact (MomentGrowth.gaussian_power 2 _ (decay_pos hα (mul_pos zero_lt_two hT))).const_mul M

theorem Growth.rate_bound (h : Growth f M) (hg : Admissible α g) (hα : 0 < α)
    (ha : 0 < a) (hs : s ∈ Icc a T) (hb : |b| ≤ 1) (v : Velocity) :
    ‖rate f g s b v‖ ≤ 2 * productBound a α T M v := by
  have he := hg.estimates hα ha hs v
  have hp := (norm_nonneg _).trans (h.log v)
  unfold rate productBound
  rw [two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (h.defect _) he.value (norm_nonneg _) hp
  · rw [norm_mul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
    rw [norm_mul]
    exact mul_le_mul (h.log _) he.time (norm_nonneg _) hp

private theorem div_measurable {X : Velocity → Velocity} (h : Differentiable ℝ X) :
    Measurable (velocityDivergence X) := by
  rw [show velocityDivergence X = ShortHeat.trace ∘ fderiv ℝ X from
    funext fun v => divergence_trace (h v)]
  exact ShortHeat.trace.continuous.measurable.comp (measurable_fderiv _ _)

theorem Growth.defect_measurable (h : Growth f M) : Measurable (meanDefect f) :=
  (div_measurable h.flux_diff).add
    (h.flux_diff.continuous.inner (𝕜 := ℝ) h.score_cont).measurable

theorem Growth.rate_integrable (h : Growth f M) (hg : Admissible α g)
    (hα : 0 < α) (hs : 0 < s) (hb : |b| ≤ 1) : Integrable (rate f g s b) := by
  refine ((product_integrable M hα hs s).const_mul 2).mono' ?_ (ae_of_all _ fun v =>
    h.rate_bound hg hα hs ⟨le_rfl,le_rfl⟩ hb v)
  have hm : Measurable (rate f g s b) :=
    (h.defect_measurable.mul (flow_space hg.integrable hs).continuous.measurable).add
      (measurable_const.mul (h.log_diff.continuous.measurable.mul
        (div_measurable (gradient_space hg.integrable hs))))
  exact hm.aestronglyMeasurable

theorem Growth.cost_le (h : Growth f M) (v : Velocity) : cost f v ≤ M^2 := by
  rw [cost,div_le_iff₀ (pow_pos (bracket_pos v) _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.score v) 2).trans_eq (by ring)

theorem Growth.cost_continuous (h : Growth f M) : Continuous (cost f) :=
  (h.score_cont.norm.pow 2).div (by unfold bracket; fun_prop)
    (fun v => (pow_pos (bracket_pos v) 4).ne')

theorem Growth.cost_integrable (h : Growth f M) (hg : Admissible α g)
    (hα : 0 < α) (hs : 0 < s) : Integrable (fun v => cost f v * flow g s v) := by
  have hi : Integrable (envelope s α s) :=
    (gaussian_integrable_velocity (decay_pos hα (mul_pos zero_lt_two hs))).const_mul _
  refine (hi.const_mul (M^2)).mono'
    (h.cost_continuous.mul (flow_space hg.integrable hs).continuous).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ cost f v from
    div_nonneg (sq_nonneg _) (pow_pos (bracket_pos _) _).le)]
  exact mul_le_mul (h.cost_le v) (hg.estimates hα hs ⟨le_rfl,le_rfl⟩ v).value
    (norm_nonneg _) (sq_nonneg _)

end FengWangKac.ShortLog
