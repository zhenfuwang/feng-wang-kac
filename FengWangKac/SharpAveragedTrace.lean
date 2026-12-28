import FengWangKac.SharpGradientTrace

/-! # Uniform mollified logarithmic Hessian bounds including the initial slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

theorem PowerData.averaged (d : PowerData l U G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hg : ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    Slice (lowerScale l U) (upperScale l U) (2 * G) (curvatureScale G H) (smooth h (u t)) := by
  rcases ht.eq_or_lt with rfl|ht
  case inr => exact d.smoothed hh hh' t ht
  have hs := d.smoothed hh hh' 1 one_pos
  have hp := d.averaged_profile hh hh' 0 le_rfl
  have hd : ContDiff ℝ (1+1) (smooth h (u 0)) :=
    (smooth_contDiff d.initial.continuous hh).of_le
      (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))
  have hG := (d.flux 1 one_pos).gradient_nonneg
  have hH := (d.flux 1 one_pos).hessian_nonneg
  have hu (v) := (d.smooth_continuous_time hc h v).mono (Icc_subset_Ici_self (b := 1))
  refine ⟨hs.lower,hs.upper,hp,hd,flux_of_density_bounds hp.pos hd (by positivity)
    (show 0 ≤ 4 * (H + G^2) by positivity) ?_ ?_⟩
  · intro v
    exact initial_le_of_positive (d.smooth_gradient_trace hg hh v).norm
      ((hu v).mul continuousOn_const) fun t ht =>
        smooth_gradient_le (d.diff t ht.le) (d.profile t ht.le).pos (d.flux t ht) hh hh' v
  intro v
  have hv := hp.pos v
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine initial_le_of_positive (d.smooth_second_trace hg hh v x).norm
    (((hu v).mul continuousOn_const).mul continuousOn_const) ?_
  intro t ht
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right (smooth_hessian_le (d.diff t ht.le) (d.profile t ht.le).pos
      (d.flux t ht) hh hh' v) (norm_nonneg _))

end FengWangKac.Sharp
