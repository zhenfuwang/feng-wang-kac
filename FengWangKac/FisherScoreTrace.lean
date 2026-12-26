import FengWangKac.LocalLandauBasic
import FengWangKac.HessianTrace
import FengWangKac.MomentTrace

/-!
# Continuity of the score from estimates on finite intervals

Freeze the trajectory at a time later than the point in question.
The finite difference estimate for the log density then gives continuity
of the score through the initial time using only a bound on the Hessian.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace FengWangKac.LocalLandauInputs

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem differentiable_nonneg_time (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 ≤ t) :
    Differentiable ℝ (u t) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h.initial.differentiable
  exact (h.space t ht).differentiable (by simp)

/-- Local quadratic growth of the log Hessian suffices for continuity
of the velocity score on the closed time half-space. -/
theorem score_continuous (h : LocalLandauInputs a u) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  intro z hz
  let T := z.1 + 1
  have hzT : z.1 < T := lt_add_one _
  have hT := lt_of_le_of_lt (show 0 ≤ z.1 from hz.1) hzT
  obtain ⟨_,_,_,_,_,H,_,hb⟩ := h.profile T hT
  let f := fun t => u (min t T)
  have hm (t : ℝ) (ht : 0 ≤ t) : 0 ≤ min t T := le_min ht hT.le
  have hp (t : ℝ) (ht : 0 ≤ t) := h.pos _ (hm t ht)
  have hd (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (logDensity (f t)) :=
    (h.differentiable_nonneg_time _ (hm t ht)).log fun v => (hp t ht v).ne'
  have hg (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (logGradient (f t)) ∧
      ∀ v, ‖logHessian (f t) v‖ ≤ max H a.L₂ * bracket v ^ 2 := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [show f 0 = u 0 by simp only [f,min_eq_left hT.le]]
      exact ⟨h.initial.gradient_diff, fun v => (h.initial.hessian_bound v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
    have hf := hb _ (lt_min ht hT) (min_le_right _ _)
    exact ⟨hf.diff, fun v => (hf.hessian v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hc : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) :=
    h.classical.choose_spec.continuous.comp
      ((continuous_fst.min continuous_const).prodMk continuous_snd).continuousOn
      (fun y hy => ⟨hm y.1 hy.1,mem_univ _⟩)
  have hs := continuousOn_logGradient_of_hessian (f := f) hp hc hd
    (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2)
  refine (hs z hz).congr_of_eventuallyEq_of_mem ?_ hz
  have hfst : ∀ᶠ y : ℝ × Velocity in 𝓝 z, y.1 < T :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds hzT)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hfst] with y hy
  simp only [f,min_eq_left hy.le]

/-- Continuity of the ordinary gradient, used by the cylinder maximum principle. -/
theorem absolute_gradient_continuous (h : LocalLandauInputs a u) :
    ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) :=
  (h.classical.choose_spec.continuous.smul h.score_continuous).congr fun z hz =>
    gradient_eq_density_smul_logGradient (h.differentiable_nonneg_time _ hz.1) (h.pos _ hz.1) z.2

end FengWangKac.LocalLandauInputs
