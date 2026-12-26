import FengWangKac.ShortHeatKernelBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of heat convolutions

The first and second spatial derivatives and the time derivative transfer
to the kernel under the same local domination. This gives the heat
equation for measurable data, with the time derivative continuous for
each positive time.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace Filter Metric
open scoped InnerProductSpace Topology

namespace FengWangKac.ShortHeat

variable {s a α : ℝ} {g : Velocity → ℝ}

section Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : Velocity → E}

def conv (p : Velocity → E) (g : Velocity → ℝ) (x : Velocity) : E :=
  ∫ y, g y • p (x-y)

theorem conv_integrable (hg : Integrable g) (hs : 0 < s) (hp : Measurable p)
    (hb : ∀ z, ‖p z‖ ≤ major s z) (x : Velocity) :
    Integrable (fun y => g y • p (x-y)) := by
  refine (hg.norm.mul_const (factor s * gain (2*s))).mono'
    (hg.aestronglyMeasurable.smul (hp.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    ?_
  filter_upwards with y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hb _).trans (major_bound hs le_rfl _)) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem conv_bound (h : Admissible α g) (ha : 0 < a) (hs : a ≤ s)
    (hb : ∀ z, ‖p z‖ ≤ major s z) (x : Velocity) :
    ‖conv p g x‖ ≤ factor a * flow g (2*s) x := by
  rw [flow,← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((flow_integrable h.integrable (mul_pos zero_lt_two (ha.trans_le hs)) x).const_mul _) ?_
  filter_upwards [h.bounds] with y hy
  rw [norm_smul, Real.norm_of_nonneg hy.1, mul_comm (g y), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hb _).trans (major_le ha hs _)) hy.1

theorem conv_space (hg : Integrable g) (hs : 0 < s) (hp : Differentiable ℝ p)
    (hb : ∀ z, ‖p z‖ ≤ major s z) (hd : ∀ z, ‖fderiv ℝ p z‖ ≤ major s z)
    (x : Velocity) :
    HasFDerivAt (conv p g) (conv (fderiv ℝ p) g x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => g y • p (x-y)) (F' := fun x y => g y • fderiv ℝ p (x-y))
    zero_lt_one (Eventually.of_forall fun v =>
      (conv_integrable hg hs hp.continuous.measurable hb v).aestronglyMeasurable)
    (conv_integrable hg hs hp.continuous.measurable hb x)
    (conv_integrable hg hs (measurable_fderiv ℝ p) hd x).aestronglyMeasurable
    ?_ (hg.norm.mul_const (factor s * gain (2*s))) ?_
  · filter_upwards with y z _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hd _).trans (major_bound hs le_rfl _)) (norm_nonneg _)
  · filter_upwards with y z _
    exact ((hp (z-y)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)).const_smul (g y)

end Convolution

end FengWangKac.ShortHeat
