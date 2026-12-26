import FengWangKac.ShortPairBasic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# One derivative on the logarithmic density

The logarithmic growth estimates make the Gaussian convolutions finite.
Differentiation after translation puts one derivative on the data. We
use this representation to estimate differences of the smoothed score.
-/

noncomputable section
open MeasureTheory Real Filter Metric
open scoped Topology

namespace FengWangKac.ShortPair

open ShortHeat

variable {s G H : ℝ} {f : Velocity → ℝ}

structure Data (f : Velocity → ℝ) (G : ℝ) : Prop where
  nonneg : 0 ≤ G
  diff : Differentiable ℝ (logDensity f)
  continuous : Continuous (logGradient f)
  bound : ∀ y, ‖logGradient f y‖ ≤ G * bracket y

theorem of_flux (hf : Differentiable ℝ (logDensity f)) (h : FluxBounds f G H) : Data f G :=
  ⟨h.gradient_nonneg,hf,h.diff.continuous,h.gradient⟩

theorem flow_shift (g : Velocity → ℝ) (s : ℝ) (x : Velocity) :
    flow g s x = ∫ z, kernel s z * g (x-z) := by
  rw [flow, ← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]

private theorem moment (hs : 0 < s) : Integrable (fun z => kernel s z * bracket z ^ 2) := by
  have hc : Continuous (fun z : Velocity => bracket z ^ 2) := by simp; fun_prop
  refine ((kernel_integrable (mul_pos zero_lt_two hs)).const_mul
    (spread * (1 + 8*s))).mono' ((kernel_continuous s).mul hc).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (kernel_pos hs z).le (sq_nonneg _)),
    kernel_split hs,mul_right_comm,mul_assoc spread,bracket_sq,neg_div,exp_neg]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ spread_pos.le)
    (kernel_pos (by positivity) _).le
  rw [inv_mul_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
  field_simp
  linarith [sq_nonneg ‖z‖,sq_nonneg s]

private theorem translate_bound (x z : Velocity) :
    bracket (x-z)^2 ≤ 2 * bracket x^2 * bracket z^2 := by
  have hb := sum_sq (x-z) (-z)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hb
  simp only [bracket_sq]
  linarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖z‖)]

namespace Data

theorem abs_log (h : Data f G) (x : Velocity) :
    ‖logDensity f x‖ ≤ (|logDensity f 0| + 2*G) * bracket x ^ 2 := by
  have h1 := logDensity_sub_le h.nonneg h.diff h.bound x 0
  have h2 := logDensity_sub_le h.nonneg h.diff h.bound 0 x
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at h1 h2
  rw [Real.norm_eq_abs,bracket_sq]
  unfold logDensity
  have h3 := mul_nonneg (abs_nonneg (log (f 0))) (sq_nonneg ‖x‖)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log (f 0))],by linarith [le_abs_self (log (f 0))]⟩

theorem log_int (h : Data f G) (hs : 0 < s) (x : Velocity) :
    Integrable (fun z => kernel s z * logDensity f (x-z)) := by
  have hc := (kernel_continuous s).mul (h.diff.continuous.comp
    ((continuous_const (y := x)).sub continuous_id))
  refine ((moment hs).const_mul ((|logDensity f 0| + 2*G) * (2 * bracket x ^ 2))).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul,Real.norm_of_nonneg (kernel_pos hs _).le]
  have := h.nonneg
  refine (mul_le_mul_of_nonneg_left ((h.abs_log _).trans
    (mul_le_mul_of_nonneg_left (translate_bound x z) (by positivity))) (kernel_pos hs _).le).trans_eq ?_
  ring

theorem score_int (h : Data f G) (hs : 0 < s) (x : Velocity) :
    Integrable (fun y => kernel s (x-y) • logGradient f y) := by
  rw [← integrable_comp_sub_left _ x]
  simp only [sub_sub_cancel]
  refine ((moment hs).const_mul (G * (2 * bracket x ^ 2))).mono'
    ((kernel_continuous s).smul (h.continuous.comp
      ((continuous_const (y := x)).sub continuous_id))).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_smul,Real.norm_of_nonneg (kernel_pos hs _).le]
  have hle := (le_self_pow₀ (bracket_ge_one (x-z)) (by decide : 2 ≠ (0:ℕ))).trans
    (translate_bound x z)
  refine (mul_le_mul_of_nonneg_left ((h.bound _).trans (mul_le_mul_of_nonneg_left hle h.nonneg))
    (kernel_pos hs _).le).trans_eq ?_
  ring

theorem potential_derivative (h : Data f G) (hs : 0 < s) (x : Velocity) :
    HasFDerivAt (potential f s) (∫ y, kernel s (x-y) • fderiv ℝ (logDensity f) y) x := by
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]
  have he : potential f s = fun v => ∫ z, kernel s z * logDensity f (v-z) :=
    funext (flow_shift (logDensity f) s)
  rw [he]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun v z => kernel s z * logDensity f (v-z))
    (F' := fun v z => kernel s z • fderiv ℝ (logDensity f) (v-z))
    zero_lt_one (Eventually.of_forall fun v => (h.log_int hs v).aestronglyMeasurable)
    (h.log_int hs x) ?_ ?_ ((moment hs).const_mul (G * (2 * (2 * bracket x)^2))) ?_
  · exact ((kernel_continuous s).measurable.smul
      ((measurable_fderiv ℝ (logDensity f)).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with z v hv
    rw [mem_ball,dist_eq_norm] at hv
    have hv' : bracket v ≤ 2 * bracket x := by
      linarith [bracket_le_dist_add v x,bracket_ge_one x]
    have hle := (le_self_pow₀ (bracket_ge_one (v-z)) (by decide : 2 ≠ (0:ℕ))).trans
      ((translate_bound v z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos v).le hv' 2)
          zero_le_two) (sq_nonneg _)))
    have heq : ‖logGradient f (v-z)‖ = ‖fderiv ℝ (logDensity f) (v-z)‖ := by
      simp [logGradient,gradient]
    rw [norm_smul,Real.norm_of_nonneg (kernel_pos hs _).le,← heq]
    refine (mul_le_mul_of_nonneg_left ((h.bound _).trans (mul_le_mul_of_nonneg_left hle h.nonneg))
      (kernel_pos hs _).le).trans_eq ?_
    ring
  · filter_upwards with z v _
    exact ((h.diff (v-z)).hasFDerivAt.comp v
      ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const z)).const_mul (kernel s z)

theorem potential_gradient (h : Data f G) (hs : 0 < s) (x : Velocity) :
    gradient (potential f s) x = ∫ y, kernel s (x-y) • logGradient f y := by
  apply (InnerProductSpace.toDual ℝ Velocity).injective
  rw [gradient, LinearIsometryEquiv.apply_symm_apply,(h.potential_derivative hs x).fderiv]
  let L := (InnerProductSpace.toDual ℝ Velocity).toContinuousLinearEquiv.toContinuousLinearMap
  change _ = L (∫ y, kernel s (x-y) • logGradient f y)
  rw [← L.integral_comp_comm (h.score_int hs x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [map_smulₛₗ, RingHom.id_apply]
  simp [L,logGradient,gradient]

end Data

end FengWangKac.ShortPair
