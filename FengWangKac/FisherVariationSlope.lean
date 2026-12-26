import FengWangKac.FisherVariationSpace
import FengWangKac.BernsteinTime

/-!
# Controlling the difference quotient in time

The secant of the density has a common Gaussian majorant in a
neighborhood of every positive time. The symmetric test multiplying
this secant is continuous in that neighborhood and has only quadratic
growth.
-/

noncomputable section
open MeasureTheory Real Metric Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace FengWangKac.FisherVariation

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {t s l L G H : ℝ}

theorem continuous_divergence (h : LocalLandauInputs a u) :
    ContinuousOn (fun z : ℝ × Velocity => velocityDivergence (logGradient (u z.1)) z.2)
      (Ioi 0 ×ˢ univ) := by
  have hc := smooth_score h.smooth (fun t ht => h.pos t ht.le)
  unfold velocityDivergence
  refine continuousOn_finset_sum _ fun k _ => ?_
  let P := EuclideanSpace.proj (𝕜 := ℝ) k
  have hd : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => logGradient (u z.1) z.2 k)
      (Ioi 0 ×ˢ univ) := P.contDiff.comp_contDiffOn hc
  exact P.continuous.comp_continuousOn (Bernstein.smooth_joint_gradient hd).continuousOn

theorem continuous_test (h : LocalLandauInputs a u) (v : Velocity) :
    ContinuousOn (fun r => test (u r) (u t) v) (Ioi 0) := by
  have hv : ContinuousOn (fun r : ℝ => (r,v)) (Ioi 0) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have he : MapsTo (fun r : ℝ => (r,v)) (Ioi 0) (Ioi 0 ×ˢ univ) :=
    fun _ hr => ⟨hr,mem_univ _⟩
  have hs := smooth_score h.smooth (fun r hr => h.pos r hr.le)
  exact (((continuous_divergence h).comp hv he).add continuousOn_const |>.add
    ((hs.continuousOn.comp hv he).inner (𝕜 := ℝ) continuousOn_const)).neg

theorem continuous_test_self (h : LocalLandauInputs a u) (ht : 0 < t) :
    Continuous (test (u t) (u t)) := by
  have he := (continuous_divergence h).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  obtain ⟨_,_,_,_,_,_,hb⟩ := h.nearby t ht
  have hg := (hb t (mem_ball_self ht)).2.1.diff.continuous
  exact ((he.add he).add (hg.inner (𝕜 := ℝ) hg)).neg

def scale (l L G H : ℝ) :=
  3 * massFluxScale G H (L * exp (l/3) / (l/3)) (2 * (l/3))

theorem density_derivative_bound (hl : 0 < l) (hL : 0 < L) {f : Velocity → ℝ}
    (hp : GaussianProfile l L f) (hf : FluxBounds f G H) (hd : Differentiable ℝ f)
    (v : Velocity) :
    ‖velocityDivergence (landauMassFlux f) v‖ ≤ scale l L G H * exp (-(2*(l/3)) * ‖v‖^2) := by
  have hw := hp.fluxWeight hl hL
  rw [Real.norm_eq_abs,scale,mul_assoc]
  exact (velocityDivergence_le (hf.massFlux_diff hw hd v)).trans
    (mul_le_mul_of_nonneg_left (hf.massFlux_derivative_bound hw hd hp.pos v) (by norm_num))

theorem slope_bound (h : LocalLandauInputs a u) (ht : 0 < t) (hl : 0 < l) (hL : 0 < L)
    (hb : ∀ r ∈ ball t t, GaussianProfile l L (u r) ∧ FluxBounds (u r) G H ∧ Differentiable ℝ (u r))
    (hs : s ∈ ball t t) (hne : s ≠ t) (v : Velocity) :
    ‖test (u s) (u t) v * slope (fun r => u r v) t s‖ ≤
      entropyEnvelope (6*H + G^2) (scale l L G H) (2*(l/3)) v := by
  let D (r : ℝ) := velocityDivergence (landauMassFlux (u r)) v
  have hd (r : ℝ) (hr : r ∈ ball t t) :
      HasDerivWithinAt (fun r => u r v) (D r) (ball t t) r := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hr
    exact (h.divergence r (by linarith) v).hasDerivWithinAt
  have he (r : ℝ) (hr : r ∈ ball t t) :
      ‖D r‖ ≤ scale l L G H * exp (-(2*(l/3)) * ‖v‖^2) :=
    density_derivative_bound hl hL (hb r hr).1 (hb r hr).2.1 (hb r hr).2.2 v
  have hq := (convex_ball t t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd he (mem_ball_self ht) hs
  have h₁ := test_bound (hb s hs).2.1 (hb t (mem_ball_self ht)).2.1 v
  rw [norm_mul]
  refine mul_le_mul h₁ ?_ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  rw [slope_def_field,norm_div,div_le_iff₀ (norm_sub_pos_iff.mpr hne)]
  exact hq

end FengWangKac.FisherVariation
