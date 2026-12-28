import FengWangKac.SharpSobolevSmoothing
import FengWangKac.SharpSmoothTransferEstimate

/-! # Relative comparisons through the initial time under weak logarithmic derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

theorem PowerData.near_initial (d : PowerData l U G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    u 0 v ≤ smooth h (u 0) v * shiftFactor G h v := by
  have hs := (d.smooth_continuous_time hc h v).mono (Icc_subset_Ici_self (b := 1))
  refine initial_le_of_positive ((hc v).mono Icc_subset_Ici_self)
    (hs.mul continuousOn_const) (fun t ht => ?_)
  exact (div_le_iff₀ (shiftFactor_pos _ _ _)).mp
    (smooth_near (d.diff t ht.le) (d.profile t ht.le).pos (d.flux t ht) hh hh' v).1

def traceCost (l U G H : ℝ) := 1 + ratioConstant l U G H 2 ^ 2

theorem traceCost_pos (l U G H : ℝ) : 0 < traceCost l U G H :=
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)

theorem PowerData.renyi_pair (d : PowerData l U G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    (Integrable (renyiIntegrand 1 (smooth h (u t)) (u t)) ∧
      renyiDivergence 1 (smooth h (u t)) (u t) ≤ traceCost l U G H * h^4) ∧
    (Integrable (renyiIntegrand 1 (u t) (smooth h (u t))) ∧
      renyiDivergence 1 (u t) (smooth h (u t)) ≤ traceCost l U G H * h^4) := by
  have hf := (d.profile t ht).toPositiveDensity
  have hg := (d.averaged_profile hh hh' t ht).toPositiveDensity
  obtain ⟨hi,hj,he⟩ := d.smooth_moment hc (by norm_num : (1:ℝ) ≤ 2) hh hh' t ht
  have hn (f g) (hf : PositiveDensity f) : 0 ≤ weightedNorm f g 2 :=
    Real.rpow_nonneg (integral_nonneg fun v =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.pos v).le) _
  have h₁ := renyi_two_bound hf hg hi ((le_add_of_nonneg_right (hn _ _ hg)).trans he)
  have h₂ := renyi_two_bound hg hf hj ((le_add_of_nonneg_left (hn _ _ hf)).trans he)
  have hx : ratioConstant l U G H 2 ^ 2 * h^4 ≤ traceCost l U G H * h^4 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact ⟨⟨h₁.1,h₁.2.trans hx⟩,h₂.1,h₂.2.trans hx⟩

end FengWangKac.Sharp
