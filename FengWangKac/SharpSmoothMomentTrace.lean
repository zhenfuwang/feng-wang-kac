import FengWangKac.SharpRatioTrace

/-! # Two-sided weighted smoothing estimates under positive-time score bounds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

def ratioConstant (l U G H p : ℝ) :=
  let B := 2 + 4*G
  4 * (H+G^2) * (momentBound l U B p ^ p⁻¹ +
    momentBound (lowerScale l U) (upperScale l U) B p ^ p⁻¹)

theorem PowerData.smooth_moment (d : PowerData l U G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hp : 1 ≤ p) (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => |smooth h (u t) v / u t v - 1| ^ p * u t v) ∧
    Integrable (fun v => |u t v / smooth h (u t) v - 1| ^ p * smooth h (u t) v) ∧
    weightedNorm (u t) (fun v => smooth h (u t) v / u t v - 1) p +
      weightedNorm (smooth h (u t)) (fun v => u t v / smooth h (u t) v - 1) p ≤
        ratioConstant l U G H p * h^2 := by
  have hG := (d.flux 1 one_pos).gradient_nonneg
  have hH := (d.flux 1 one_pos).hessian_nonneg
  have hA : 0 ≤ 4 * (H+G^2) * h^2 := by positivity
  have hx := d.ratios hc hh hh' t ht
  have he := ratio_majorant_le hG hH hh'
  have hm := (d.diff t ht).continuous
  have hs := (smooth_contDiff hm hh).continuous
  have ho : Measurable (fun _ : Velocity => (1:ℝ)) := measurable_const
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨hi,h₁⟩ := exp_norm (B := 2+4*G) d.lower d.upper hA hp' (d.profile t ht)
    ((hs.measurable.div hm.measurable).sub ho) (fun v => (hx v).1.trans (he v))
  have hg := d.smoothed hh hh' 1 one_pos
  obtain ⟨hj,h₂⟩ := exp_norm (B := 2+4*G) hg.lower hg.upper hA hp' (d.averaged_profile hh hh' t ht)
    ((hm.measurable.div hs.measurable).sub ho) (fun v => (hx v).2.trans (he v))
  refine ⟨hi,hj,(add_le_add h₁ h₂).trans_eq ?_⟩
  unfold ratioConstant
  ring

end FengWangKac.Sharp
