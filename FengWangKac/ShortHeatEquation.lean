import FengWangKac.ShortHeatTransfer

/-!
# The heat equation for measurable initial data

Both temporal and spatial differentiation transfer to the Gaussian
kernel. The time derivative is the divergence of the spatial gradient.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace Filter Metric
open scoped InnerProductSpace Topology

namespace FengWangKac.ShortHeat

variable {s a T α : ℝ} {g : Velocity → ℝ}

theorem flow_eq_conv (g : Velocity → ℝ) (s : ℝ) : flow g s = conv (kernel s) g := by
  funext x
  simp only [flow, conv, smul_eq_mul, mul_comm]

theorem flow_space (hg : Integrable g) (hs : 0 < s) : Differentiable ℝ (flow g s) := by
  rw [flow_eq_conv]
  exact fun x => (conv_space hg hs (fun z => (kernel_space s z).differentiableAt)
    (kernel_major hs) (kernel_derivative_major hs) x).differentiableAt

theorem flow_gradient (hg : Integrable g) (hs : 0 < s) :
    gradient (flow g s) = conv (jet s) g := by
  funext x
  have hd := conv_space hg hs (fun z => (kernel_space s z).differentiableAt)
    (kernel_major hs) (kernel_derivative_major hs) x
  have hi := conv_integrable hg hs (jet_diff s).continuous.measurable (jet_major hs) x
  apply (toDual ℝ Velocity).injective
  rw [gradient, LinearIsometryEquiv.apply_symm_apply, flow_eq_conv, hd.fderiv]
  let L := (toDual ℝ Velocity).toContinuousLinearEquiv.toContinuousLinearMap
  change _ = L (∫ y, g y • jet s (x-y))
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smulₛₗ, (kernel_space s _).fderiv]
  rfl

theorem gradient_space (hg : Integrable g) (hs : 0 < s) :
    Differentiable ℝ (gradient (flow g s)) := by
  rw [flow_gradient hg hs]
  exact fun x => (conv_space hg hs (jet_diff s) (jet_major hs)
    (jet_derivative_major hs) x).differentiableAt

theorem laplace_eq_conv (hg : Integrable g) (hs : 0 < s) :
    velocityDivergence (gradient (flow g s)) = conv (rate s) g := by
  funext x
  have hd := conv_space hg hs (jet_diff s) (jet_major hs) (jet_derivative_major hs) x
  have hi := conv_integrable hg hs (measurable_fderiv ℝ (jet s)) (jet_derivative_major hs) x
  rw [divergence_trace (gradient_space hg hs x), flow_gradient hg hs, hd.fderiv]
  unfold conv
  rw [← trace.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul, jet_trace]

theorem flow_time (hg : Integrable g) (hs : 0 < s) (x : Velocity) :
    HasDerivAt (fun r => flow g r x) (velocityDivergence (gradient (flow g s)) x) s := by
  have hr : Continuous (rate s) := by
    unfold rate score
    exact (kernel_continuous s).mul (by fun_prop)
  have hb (u : ℝ) (hu : u ∈ ball s (s/2)) : s/2 ≤ u := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hu
    linarith
  simp_rw [laplace_eq_conv hg hs,flow_eq_conv]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => g y • kernel r (x-y)) (F' := fun r y => g y • rate r (x-y))
    (half_pos hs) ?_ (conv_integrable hg hs (kernel_continuous s).measurable (kernel_major hs) x)
    (conv_integrable hg hs hr.measurable (rate_major hs) x).aestronglyMeasurable ?_
    (hg.norm.mul_const (factor (s/2) * gain (2*(s/2)))) ?_).2
  · filter_upwards [lt_mem_nhds hs] with u hu
    exact (conv_integrable hg hu (kernel_continuous u).measurable (kernel_major hu) x).aestronglyMeasurable
  · filter_upwards with y u hu
    have h := hb u hu
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((rate_major ((half_pos hs).trans_le h) _).trans
      (major_bound (half_pos hs) h _)) (norm_nonneg _)
  · filter_upwards with y u hu
    exact (kernel_time ((half_pos hs).trans_le (hb u hu)) _).const_smul (g y)

theorem gradient_time (hg : Integrable g) (ha : 0 < a) (x : Velocity) :
    ContinuousOn (fun s => gradient (flow g s) x) (Icc a T) := by
  refine ContinuousOn.congr (f := fun s => conv (jet s) g x) ?_
    (fun s hs => congrFun (flow_gradient hg (ha.trans_le hs.1)) x)
  refine continuousOn_of_dominated (F := fun s y => g y • jet s (x-y))
    (fun s hs => (conv_integrable hg (ha.trans_le hs.1) (jet_diff s).continuous.measurable
      (jet_major (ha.trans_le hs.1)) x).aestronglyMeasurable) ?_
    (hg.norm.mul_const (factor a * gain (2*a))) ?_
  · intro s hs
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((jet_major (ha.trans_le hs.1) _).trans
      (major_bound ha hs.1 _)) (norm_nonneg _)
  · filter_upwards with y
    refine continuousOn_const.smul (ContinuousOn.smul ?_ ?_)
    · exact fun s hs => (kernel_time (ha.trans_le hs.1) (x-y)).continuousAt.continuousWithinAt
    · unfold score
      refine (ContinuousOn.neg (ContinuousOn.div continuousOn_const
        (continuousOn_const.mul continuousOn_id) ?_)).smul continuousOn_const
      exact fun s hs => (mul_pos zero_lt_two (ha.trans_le hs.1)).ne'

end FengWangKac.ShortHeat
