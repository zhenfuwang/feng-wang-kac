import FengWangKac.ShortMiddleJoint
import FengWangKac.ShortPairSmooth
import FengWangKac.LocalLandauBasic
import FengWangKac.MovingLogSmooth

/-!
# Continuity of the weighted score term

On each fixed positive-time interval the squared score divided by the
fourth power of the velocity bracket is bounded. The bound need not be
uniform over solutions. It is used only for continuity, and disappears
from the final comparison after cancellation.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortMiddle

open ShortPair ShortHeat

variable {N : ℕ} {a : InitialBounds} {u : ℝ → Velocity → ℝ}
  {L s G : ℝ} {D : ℝ → Configuration N → ℝ}

theorem log_diff (hu : LocalLandauInputs a u) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (logDensity (u t)) :=
  ((hu.space _ ht).differentiable (by simp)).log (fun x => (hu.pos t ht.le x).ne')

theorem budget_time (hu : LocalLandauInputs a u) (hs : 0 < s)
    (h : ∀ θ ∈ Icc s (2*s), Data (u θ) G) (x : Velocity) :
    ContinuousOn (fun θ => budget (u θ) s x) (Icc s (2*s)) := by
  unfold budget flow
  refine continuousOn_of_dominated
    (fun θ hθ => ((h θ hθ).budget_int hs x).aestronglyMeasurable)
    ?_ ((kernel_integrable_shift hs x).mul_const (G^2)) ?_
  · intro θ hθ
    filter_upwards with y
    have hy := bracket_pos y
    have hk := kernel_pos hs (x-y)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < bracket y ^ 4)).mpr ?_)
      hk.le
    refine (pow_le_pow_left₀ (norm_nonneg _) ((h θ hθ).bound y) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (bracket_ge_one _) (by decide)) (sq_nonneg _)
  · filter_upwards with y
    have hc := (continuousOn_logGradient hu.smooth hu.pos y).mono
      (show Icc s (2*s) ⊆ Ioi 0 from fun _ hθ => hs.trans_le hθ.1)
    exact continuousOn_const.mul ((hc.norm.pow 2).div_const _)

theorem budget_joint (hu : LocalLandauInputs a u) (hs : 0 < s)
    (h : ParticlePath L D) (c : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => c * (∑ i, ∫ V, budget (u p.2) s (V i) * D p.1 V))
      (Icc 0 (3*s) ×ˢ Icc s (2*s)) := by
  obtain ⟨_,_,_,_,G,_,_,hb⟩ := hu.profile (2*s) (by positivity)
  have hf (θ) (hθ : θ ∈ Icc s (2*s)) : Data (u θ) G :=
    of_flux (log_diff hu (hs.trans_le hθ.1)) (hb θ (hs.trans_le hθ.1) hθ.2)
  refine continuousOn_const.mul (continuousOn_finset_sum _ fun i _ => ?_)
  refine h.continuous_rectangle (K := G^2) (φ := fun θ V => budget (u θ) s (V i))
    (by positivity) ?_ ?_ (fun V => budget_time hu hs hf (V i))
  · exact fun θ hθ => ((hf θ hθ).budget_continuous hs).measurable.comp (measurable_pi_apply i)
  · intro θ hθ V
    rw [Real.norm_of_nonneg (budget_nonneg _ hs _)]
    exact (hf θ hθ).budget_le hs _

end FengWangKac.ShortMiddle
