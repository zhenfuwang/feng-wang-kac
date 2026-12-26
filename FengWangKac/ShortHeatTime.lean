import FengWangKac.ShortHeatIntegrable

/-!
# Integrability and the entropy chain rule

On compact intervals of positive times both the spatial Fisher integral
and the derivative of the entropy integral are continuous. The majorants
in this argument are local in time and may depend on the datum.
-/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology

namespace FengWangKac.ShortHeat

variable {s a b T α : ℝ} {g : Velocity → ℝ}

theorem laplace_time (hg : Integrable g) (ha : 0 < a) (x : Velocity) :
    ContinuousOn (fun s => velocityDivergence (gradient (flow g s)) x) (Icc a T) := by
  have hr (u) : Continuous (rate u) := by
    unfold rate score
    exact (kernel_continuous u).mul (by fun_prop)
  refine ContinuousOn.congr (f := fun s => conv (rate s) g x) ?_
    (fun s hs => congrFun (laplace_eq_conv hg (ha.trans_le hs.1)) x)
  refine continuousOn_of_dominated (F := fun s y => g y • rate s (x-y))
    (fun s hs => (conv_integrable hg (ha.trans_le hs.1) (hr s).measurable
      (rate_major (ha.trans_le hs.1)) x).aestronglyMeasurable) ?_
    (hg.norm.mul_const (factor a * gain (2*a))) ?_
  · intro s hs
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((rate_major (ha.trans_le hs.1) _).trans
      (major_bound ha hs.1 _)) (norm_nonneg _)
  · filter_upwards with y
    refine continuousOn_const.smul (ContinuousOn.mul ?_ ?_)
    · exact fun s hs => (kernel_time (ha.trans_le hs.1) (x-y)).continuousAt.continuousWithinAt
    · have hp (s) (hs : s ∈ Icc a T) : 2*s ≠ 0 :=
        (mul_pos zero_lt_two (ha.trans_le hs.1)).ne'
      unfold score
      exact ((ContinuousOn.smul ((continuousOn_const.div
        (continuousOn_const.mul continuousOn_id) hp).neg) continuousOn_const).norm.pow 2).sub
          (continuousOn_const.div (continuousOn_const.mul continuousOn_id) hp)

theorem Admissible.fisher_measurable (h : Admissible α g) (hs : 0 < s) :
    AEStronglyMeasurable (weightedFisher g s) volume := by
  have hc : Continuous (weightedFisher g s) := by
    simp_rw [show weightedFisher g s = fun x => weight x * fisher g s x from
      funext (weightedFisher_eq g s)]
    exact weight_diff.continuous.mul (((gradient_space h.integrable hs).continuous.norm.pow 2).div
      (flow_space h.integrable hs).continuous (fun x => (h.flow_pos hs x).ne'))
  exact hc.aestronglyMeasurable

theorem Admissible.fisher_integrable (h : Admissible α g) (hα : 0 < α) (hs : 0 < s) :
    Integrable (weightedFisher g s) := by
  refine (bound_integrable hs hα hs).mono' (h.fisher_measurable hs) ?_
  filter_upwards with x
  exact weightedFisher_bound hs h hs (h.estimates hα hs ⟨le_rfl,le_rfl⟩ x)

theorem Admissible.fisher_time (h : Admissible α g) (hα : 0 < α)
    (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun s => ∫ x, weightedFisher g s x) (Icc a b) := by
  refine continuousOn_of_dominated (F := weightedFisher g)
    (fun s hs => h.fisher_measurable (ha.trans_le hs.1)) ?_
    (bound_integrable ha hα hb) ?_
  · intro s hs
    filter_upwards with x
    exact weightedFisher_bound ha h (ha.trans_le hs.1) (h.estimates hα ha hs x)
  · filter_upwards with x
    have hf : ContinuousOn (fun s => flow g s x) (Icc a b) :=
      fun s hs => (flow_time h.integrable (ha.trans_le hs.1) x).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (((gradient_time h.integrable ha x).norm.pow 2).div hf
      (fun s hs => (h.flow_pos (ha.trans_le hs.1) x).ne'))

theorem Admissible.rate_measurable (h : Admissible α g) (hs : 0 < s) :
    AEStronglyMeasurable (entropyRate g s) volume := by
  have hd : Measurable (velocityDivergence (gradient (flow g s))) := by
    rw [show velocityDivergence (gradient (flow g s)) = trace ∘ fderiv ℝ (gradient (flow g s))
      from funext fun x => divergence_trace (gradient_space h.integrable hs x)]
    exact trace.continuous.measurable.comp (measurable_fderiv _ _)
  exact (h.multiplier_diff hs).continuous.aestronglyMeasurable.mul hd.aestronglyMeasurable

theorem Admissible.rate_integrable (h : Admissible α g) (hα : 0 < α) (hs : 0 < s) :
    Integrable (entropyRate g s) := by
  obtain ⟨C,_,hl⟩ := h.log_bound hα hs (le_refl s)
  refine ((bound_integrable hs hα hs).const_mul C).mono' (h.rate_measurable hs) ?_
  filter_upwards with x
  exact entropyRate_bound (hl s ⟨le_rfl,le_rfl⟩ x) (h.estimates hα hs ⟨le_rfl,le_rfl⟩ x)

theorem Admissible.rate_time (h : Admissible α g) (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun s => ∫ x, entropyRate g s x) (Icc a b) := by
  obtain ⟨C,_,hl⟩ := h.log_bound hα ha hab
  refine continuousOn_of_dominated (F := entropyRate g)
    (fun s hs => h.rate_measurable (ha.trans_le hs.1)) ?_
    ((bound_integrable ha hα (ha.trans_le hab)).const_mul C) ?_
  · intro s hs
    filter_upwards with x
    exact entropyRate_bound (hl s hs x) (h.estimates hα ha hs x)
  · filter_upwards with x
    have hf : ContinuousOn (fun s => flow g s x) (Icc a b) :=
      fun s hs => (flow_time h.integrable (ha.trans_le hs.1) x).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul ((hf.log
      (fun s hs => (h.flow_pos (ha.trans_le hs.1) x).ne')).add continuousOn_const)).mul
        (laplace_time h.integrable ha x)

theorem Admissible.entropy_integrable (h : Admissible α g) (hα : 0 < α) (hs : 0 < s) :
    Integrable (entropy g s) := by
  have hc : Continuous (entropy g s) :=
    weight_diff.continuous.mul (continuous_mul_log.comp (flow_space h.integrable hs).continuous)
  exact ((moment_integrable hα hs).const_mul 2).mono' hc.aestronglyMeasurable
    (ae_of_all _ (h.entropy_bound hα hs le_rfl))

theorem Admissible.entropy_derivative (h : Admissible α g) (hα : 0 < α) (hs : 0 < s) :
    HasDerivAt (fun r => ∫ x, entropy g r x) (∫ x, entropyRate g s x) s := by
  have hp := half_pos hs
  have hb (u : ℝ) (hu : u ∈ ball s (s/2)) : u ∈ Icc (s/2) (2*s) := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hu
    constructor <;> linarith
  obtain ⟨C,_,hl⟩ := h.log_bound hα hp (show s/2 ≤ 2*s by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := entropy g) (F' := entropyRate g) hp ?_ (h.entropy_integrable hα hs)
    (h.rate_measurable hs) ?_ ((bound_integrable hp hα (mul_pos zero_lt_two hs)).const_mul C)
    ?_).2
  · filter_upwards [lt_mem_nhds hs] with u hu
    exact (h.entropy_integrable hα hu).aestronglyMeasurable
  · filter_upwards with x u hu
    exact entropyRate_bound (hl u (hb u hu) x) (h.estimates hα hp (hb u hu) x)
  · filter_upwards with x u hu
    have hu' := hp.trans_le (hb u hu).1
    have hm := (Real.hasDerivAt_mul_log (h.flow_pos hu' x).ne').comp u
      (flow_time h.integrable hu' x)
    simpa only [entropyRate,entropy,multiplier,Function.comp_def,mul_assoc] using hm.const_mul (weight x)

end FengWangKac.ShortHeat
