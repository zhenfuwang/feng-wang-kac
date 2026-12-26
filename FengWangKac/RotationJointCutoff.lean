import FengWangKac.RotationCenter

/-!
# An integrated Fisher estimate for a symmetric velocity pair

The two logarithmic variations share the same compact cutoff. The
error is quadratic in its gradient bound, uniformly in the radius.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.Rotation

open Commutation

variable {W : Velocity → Velocity → ℝ} {s L : ℝ}

theorem joint_cutoff (hs : 0 < s) (hL : ∀ x, ‖gradient (massCutoff s) x‖ ≤ L)
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (hp : ∀ c r, 0 < W c r)
    (he : ∀ c r, W c (-r) = W c r)
    (hi : Integrable (fun z : Velocity × Velocity => angularLoss (W z.1) z.2)
      (volume.prod volume)) :
    (∫ c, ∫ r, mask s c * (kernel s r * (lap (W c) r *
      (centerVariation (jointLog W) c r + variation (jointLog W c) r)))) ≤
      240 * L^2 * (∫ c, ∫ r, angularLoss (W c) r) := by
  have hm := mask_weight hs
  have hk := kernel_weight hs
  have hl := jointLog_smooth hW hp
  have hc := (smooth_joint_lap hW).continuous
  have h₁ := hm.int_pair hk (hc.mul (smooth_centerVariation hl).continuous)
  have h₂ := hm.int_pair hk (hc.mul (smooth_relativeVariation hl).continuous)
  let A := fun c r => mask s c * (kernel s r * (lap (W c) r * centerVariation (jointLog W) c r))
  let B := fun c r => mask s c * (kernel s r * (lap (W c) r * variation (jointLog W c) r))
  have hr : (∫ c, ∫ r, B c r) ≤ 120 * L^2 * (∫ c, ∫ r, angularLoss (W c) r) := by
    rw [← integral_const_mul]
    refine integral_mono_ae h₂.integral_prod_left (hi.integral_prod_left.const_mul _) ?_
    filter_upwards [hi.prod_right_ae] with c hci
    have h := relative_integral hs hL (smooth_slice hW c) (hp c) (he c) hci
    change (∫ r, B c r) ≤ 120 * L^2 * (∫ r, angularLoss (W c) r)
    unfold B
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h (hm.nonneg c)).trans ?_
    exact mul_le_of_le_one_left (mul_nonneg (by positivity)
      (integral_nonneg (angularLoss_nonneg (hp c)))) (mask_le s c)
  have ha : Integrable (Function.uncurry A) (volume.prod volume) := h₁
  have hb : Integrable (Function.uncurry B) (volume.prod volume) := h₂
  refine le_trans (b := (∫ c, ∫ r, A c r) + (∫ c, ∫ r, B c r)) ?_ ?_
  · refine le_of_eq (Eq.trans ?_ (integral_add ha.integral_prod_left hb.integral_prod_left))
    refine integral_congr_ae ?_
    filter_upwards [ha.prod_right_ae,hb.prod_right_ae] with c hca hcb
    refine Eq.trans ?_ (integral_add hca hcb)
    exact integral_congr_ae (ae_of_all _ fun r => by simp [A,B,mul_add])
  · refine (add_le_add (center_integral hs hL hW hp hi) hr).trans ?_
    linarith

end FengWangKac.Rotation
