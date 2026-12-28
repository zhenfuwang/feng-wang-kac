import FengWangKac.SharpAveragedTrace

/-! # Passage to the initial time in both pointwise density ratios -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

theorem PowerData.ratios (d : PowerData l U G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) (ht : 0 ≤ t) (v : Velocity) :
    |smooth h (u t) v / u t v - 1| ≤ ratioMajorant G H h v ∧
    |u t v / smooth h (u t) v - 1| ≤ ratioMajorant G H h v := by
  have he (s) (hs : 0 < s) :=
    ratio_pointwise (d.diff s hs.le) (d.profile s hs.le).pos (d.flux s hs) hh hh' v
  rcases ht.eq_or_lt with rfl|ht
  case inr => exact he t ht
  have hs := (d.smooth_continuous_time hc h v).mono (Icc_subset_Ici_self (b := 1))
  have hu := (hc v).mono (Icc_subset_Ici_self (b := 1))
  refine ⟨initial_le_of_positive ?_ continuousOn_const (fun s h => (he s h).1),
    initial_le_of_positive ?_ continuousOn_const (fun s h => (he s h).2)⟩
  · exact ((hs.div hu (fun s h => ((d.profile s h.1).pos v).ne')).sub continuousOn_const).abs
  exact ((hu.div hs (fun s h => ((d.averaged_profile hh hh' s h.1).pos v).ne')).sub
    continuousOn_const).abs

end FengWangKac.Sharp
