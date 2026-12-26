import FengWangKac.SharpSmoothDivergence
import FengWangKac.SharpSmoothFlux
import FengWangKac.MovingLog
import FengWangKac.LandauMassFlux

/-!
# Linear growth of the logarithmic time derivative

Use the flux and its first derivative before replacing the linear
velocity bracket by energy. The linear bound survives convolution.
-/

noncomputable section
open MeasureTheory Real Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {h G H A a l L : ℝ}

theorem meanDefect_linear (h : FluxBounds f G H) (hg : FluxWeight f A a)
    (v : Velocity) :
    |meanDefect f v| ≤ meanDefectScale G H A a * bracket v := by
  have hd := (velocityDivergence_le (h.weightedFlux_diff hg v)).trans
    (mul_le_mul_of_nonneg_left (h.weighted_derivative_norm hg v) (by norm_num : (0 : ℝ) ≤ 3))
  have hi := (abs_real_inner_le_norm (meanFlux f v) (logGradient f v)).trans
    (mul_le_mul (h.weighted_norm hg v) (h.gradient v) (norm_nonneg _)
      ((norm_nonneg _).trans (h.weighted_norm hg v)))
  unfold meanDefect meanDefectScale
  refine (abs_add_le _ _).trans ((add_le_add hd hi).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (bracket_pos v).le)
  exact le_of_eq (by ring)

def linearScale (l L G H : ℝ) :=
  meanDefectScale G H (L * exp (l/3)/(l/3)) (2 * (l/3))

theorem linearScale_nonneg (l L G H : ℝ) : 0 ≤ linearScale l L G H := abs_nonneg _

theorem massFlux_divergence_linear (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hd : Differentiable ℝ f) (hb : FluxBounds f G H) (v : Velocity) :
    ‖velocityDivergence (landauMassFlux f) v‖ ≤ f v * (linearScale l L G H * bracket v) := by
  have hw := hf.fluxWeight hl hL
  have hJ : Differentiable ℝ (meanFlux f) := hb.weightedFlux_diff hw
  unfold landauMassFlux
  rw [meanDefect_divergence hd hf.pos (hJ v),
    norm_mul,Real.norm_of_nonneg (hf.pos v).le,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (meanDefect_linear hb hw v) (hf.pos v).le

theorem smoothed_rate_le (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hd : Differentiable ℝ f) (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    ‖smooth h (velocityDivergence (landauMassFlux f)) v‖ ≤
      smooth h f v * (2 * linearScale l L G H * bracket v) := by
  refine smooth_norm_le hd.continuous _ _ fun y hy =>
    (massFlux_divergence_linear hl hL hf hd hb _).trans ?_
  rw [mul_comm 2,mul_assoc (linearScale l L G H)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bracket_shift hh hh' v y hy)
    (linearScale_nonneg _ _ _ _)) (hf.pos _).le

theorem smooth_density_time {u : ℝ → Velocity → ℝ} (hl : 0 < l) (hL : 0 < L)
    (hf : ∀ s, 0 < s → GaussianProfile l L (u s))
    (hc : ∀ s, 0 < s → ContDiff ℝ (1+1) (u s))
    (hb : ∀ s, 0 < s → FluxBounds (u s) G H)
    (he : ∀ s, 0 < s → LandauFluxEquationAt u s)
    (hh : 0 < h) (hh' : h ≤ 1) {t : ℝ} (ht : 0 < t) (v : Velocity) :
    HasDerivAt (fun s => smooth h (u s) v)
      (smooth h (velocityDivergence (landauMassFlux (u t))) v) t := by
  let A := linearScale l L G H
  let D := fun s => velocityDivergence (landauMassFlux (u s))
  have hA := linearScale_nonneg l L G H
  have ht' (s : ℝ) (hs : s ∈ ball t t) : 0 < s := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hs
    linarith
  have hX : ContDiff ℝ 1 (landauMassFlux (u t)) :=
    ((hc t ht).of_le (by simp)).smul ((hf t ht).meanFlux_regular hl hL (hc t ht) (hb t ht))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s y => kernel y * u s (v-h • y))
    (F' := fun s y => kernel y * D s (v-h • y)) ht ?_
    (smooth_integrable (hc t ht).continuous h v)
    (smooth_integrable (divergence_cont hX) h v).aestronglyMeasurable ?_
    (kernel_integrable.mul_const (L * (A * (2 * bracket v)))) ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (smooth_integrable (hc s hs).continuous h v).aestronglyMeasurable
  · filter_upwards with y s hs
    by_cases hy : kernel y = 0
    · simp [hy]
    have hx := ht' s hs
    have hu : u s (v-h • y) ≤ L :=
      ((hf s hx).pointwise_bounds (hc s hx).continuous _).2.trans
        (mul_le_of_le_one_right hL.le (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sq_nonneg _))))
    rw [norm_mul,Real.norm_of_nonneg (kernel_nonneg _)]
    refine mul_le_mul_of_nonneg_left
      ((massFlux_divergence_linear hl hL (hf s hx)
        ((hc s hx).differentiable (by simp)) (hb s hx) _).trans ?_) (kernel_nonneg _)
    exact mul_le_mul hu (mul_le_mul_of_nonneg_left
      (bracket_shift hh hh' v y (kernel_support y (subset_tsupport _ hy))) hA)
      (mul_nonneg hA (bracket_pos _).le) hL.le
  · filter_upwards with y s hs
    exact (he s (ht' s hs) _).const_mul (kernel y)

end FengWangKac.Sharp
