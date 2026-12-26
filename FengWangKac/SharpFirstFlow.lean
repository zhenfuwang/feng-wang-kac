import FengWangKac.SharpFirstFamily
import FengWangKac.SharpSmoothDivergence
import FengWangKac.CompactMassTest
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Weak evolution of the reference density under a physical flux -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.First

structure Flow (f : ℝ → Velocity → ℝ) (J : ℝ → Velocity → Velocity) : Prop where
  space : ∀ t, 0 ≤ t → Continuous (f t)
  time : ∀ v, ContinuousOn (fun t => f t v) (Ici 0)
  regular : ∀ t, 0 < t → ContDiff ℝ 1 (J t)
  equation : ∀ t, 0 < t → ∀ v, HasDerivAt (fun s => f s v) (velocityDivergence (J t) v) t
  bounds : ∃ b : Velocity → ℝ, Integrable b ∧
    (∀ t, 0 ≤ t → ∀ v, ‖f t v‖ ≤ b v) ∧
    ∀ t, 0 < t → ∀ v, ‖velocityDivergence (J t) v‖ ≤ b v ∧ bracket v * ‖J t v‖ ≤ b v

variable {f : ℝ → Velocity → ℝ} {J : ℝ → Velocity → Velocity} {χ : Velocity → ℝ}
  {a b t : ℝ}

def referenceRate (J : Velocity → Velocity) (χ : Velocity → ℝ) :=
  - ∫ v, ⟪gradient χ v,J v⟫_ℝ

theorem reference_ibp {X : Velocity → Velocity} (hX : ContDiff ℝ 1 X)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    Integrable (fun v => ⟪gradient χ v,X v⟫_ℝ) ∧
    (∫ v, χ v * velocityDivergence X v) = referenceRate X χ := by
  let Y := fun v => χ v • X v
  have hY : ContDiff ℝ 1 Y := (hc.of_le (by simp)).smul hX
  have hkY : HasCompactSupport Y := hk.smul_right
  obtain ⟨iY,hzero⟩ := integral_velocityDivergence (hY.differentiable le_rfl)
    (hY.continuous.integrable_of_hasCompactSupport hkY)
    ((hY.continuous_fderiv le_rfl).norm.integrable_of_hasCompactSupport (hkY.fderiv ℝ).norm)
  have hi := (hc.continuous.mul (divergence_cont hX)).integrable_of_hasCompactSupport
    (μ := volume) hk.mul_right
  have he (v : Velocity) : velocityDivergence Y v =
      χ v * velocityDivergence X v + ⟪gradient χ v,X v⟫_ℝ :=
    velocityDivergence_smul (hc.differentiable (by simp) v) (hX.differentiable le_rfl v)
  have hj : Integrable (fun v => ⟪gradient χ v,X v⟫_ℝ) := by
    refine (iY.sub' hi).congr ?_
    filter_upwards with v
    rw [he,add_sub_cancel_left]
  refine ⟨hj,eq_neg_iff_add_eq_zero.mpr ?_⟩
  rw [← integral_add hi hj]
  simp_rw [← he]
  exact hzero

theorem Flow.derivative (h : Flow f J) (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (ht : 0 < t) :
    HasDerivAt (fun s => ∫ v, χ v * f s v) (referenceRate (J t) χ) t := by
  rw [← (reference_ibp (h.regular t ht) hc hk).2]
  obtain ⟨m,hm,_,hu⟩ := h.bounds
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuous hc.continuous
  have hp (s) (hs : s ∈ Metric.ball t t) : 0 < s := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s v => χ v * f s v)
    (F' := fun s v => χ v * velocityDivergence (J s) v) ht ?_
    ((hc.continuous.mul (h.space t ht.le)).integrable_of_hasCompactSupport hk.mul_right)
    (hc.continuous.mul (divergence_cont (h.regular t ht))).aestronglyMeasurable ?_
    (hm.const_mul L) ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (hc.continuous.mul (h.space s (le_of_lt hs))).aestronglyMeasurable
  · filter_upwards with v s hs
    rw [norm_mul]
    exact mul_le_mul (hL v) (hu s (hp s hs) v).1 (norm_nonneg _)
      ((norm_nonneg _).trans (hL v))
  · filter_upwards with v s hs
    exact (h.equation s (hp s hs) v).const_mul (χ v)

end FengWangKac.Sharp.First
