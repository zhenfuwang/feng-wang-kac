import FengWangKac.RotationJoint
import FengWangKac.RotationRelative
import FengWangKac.RotationProductTest

/-!
# The center contribution to the Fisher derivative

Integrate angularly before interchanging the two velocities. The
remaining integration by parts is in the center variable only.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.Rotation

open Commutation

variable {W : Velocity → Velocity → ℝ} {s L : ℝ}

def jointLog (W : Velocity → Velocity → ℝ) (c : Velocity) := logDensity (W c)

theorem jointLog_smooth (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (hp : ∀ c r, 0 < W c r) :
    ContDiff ℝ ∞ (Function.uncurry (jointLog W)) :=
  hW.log fun z => (hp z.1 z.2).ne'

def centerTest (W : Velocity → Velocity → ℝ) (i : Fin 3) (c r : Velocity) :=
  W c r * X i (jointLog W c) r * X i (centerVariation (jointLog W) c) r

theorem centerTest_smooth (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (hp : ∀ c r, 0 < W c r) (i : Fin 3) :
    ContDiff ℝ ∞ (Function.uncurry (centerTest W i)) := by
  have hl := jointLog_smooth hW hp
  exact (hW.mul (smooth_joint_X hl i)).mul (smooth_joint_X (smooth_centerVariation hl) i)

private theorem center_slice (hs : 0 < s) (hL : ∀ x, ‖gradient (massCutoff s) x‖ ≤ L)
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (hp : ∀ c r, 0 < W c r)
    (i : Fin 3) (r : Velocity) (hi : Integrable (fun c => angularLoss (W c) r)) :
    -(40 * L^2) * (∫ c, angularLoss (W c) r) ≤
      kernel s r * (∫ c, mask s c * centerTest W i c r) := by
  have hl := jointLog_smooth hW hp
  let Y := fun c => X i (jointLog W c) r
  have hy : ContDiff ℝ ∞ Y := smooth_first (L := fun c => X i (jointLog W c))
    (smooth_joint_X hl i) r
  have hw := mask_weight hs
  have hf := smooth_first hW r
  have he (c : Velocity) : centerTest W i c r =
      W c r * Y c * linearVariation (logDensity (fun y => W y r)) Y c := by
    unfold centerTest centerVariation
    rw [X_center_variation hl]
    rfl
  simp_rw [he]
  rw [variation_ibp hw.smooth hw.compact hf (fun c => hp c r) hy,← integral_const_mul,
    ← integral_const_mul]
  refine integral_mono (hi.const_mul _)
    ((variationCost_integrable hw.smooth hw.compact hf.continuous hy).const_mul _) fun c => ?_
  have hk := (kernel_weight hs).nonneg r
  have h₁ := mul_le_mul_of_nonneg_left (center_cost s Y c (hL c)) (mul_nonneg hk (hp c r).le)
  have h₂ := mul_le_mul_of_nonneg_left (angularLoss_bound (hp c) i r (kernel_le hs r)) (sq_nonneg L)
  change -(40 * L^2) * angularLoss (W c) r ≤ kernel s r * (W c r * variationCost (mask s) Y c)
  change L^2 * (W c r * (kernel s r * Y c ^ 2)) ≤ _ at h₂
  linarith only [h₁,h₂]

theorem center_integral (hs : 0 < s) (hL : ∀ x, ‖gradient (massCutoff s) x‖ ≤ L)
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (hp : ∀ c r, 0 < W c r)
    (hi : Integrable (fun z : Velocity × Velocity => angularLoss (W z.1) z.2)
      (volume.prod volume)) :
    (∫ c, ∫ r, mask s c * (kernel s r * (lap (W c) r * centerVariation (jointLog W) c r))) ≤
      120 * L^2 * (∫ c, ∫ r, angularLoss (W c) r) := by
  have hm := mask_weight hs
  have hk := kernel_weight hs
  have hc := smooth_centerVariation (jointLog_smooth hW hp)
  have hj (i : Fin 3) := hm.int_pair hk (centerTest_smooth hW hp i).continuous
  have h₁ (i : Fin 3) :
      -(40 * L^2) * (∫ c, ∫ r, angularLoss (W c) r) ≤
        ∫ c, ∫ r, mask s c * (kernel s r * centerTest W i c r) := by
    rw [integral_integral_swap (f := fun c r => angularLoss (W c) r) hi,
      integral_integral_swap (f := fun c r => mask s c * (kernel s r * centerTest W i c r)) (hj i),
      ← integral_const_mul]
    refine integral_mono_ae (hi.integral_prod_right.const_mul _) (hj i).integral_prod_right ?_
    filter_upwards [hi.prod_left_ae] with r hr
    refine (center_slice hs hL hW hp i r hr).trans_eq ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun c => mul_left_comm _ _ _)
  have h₂ (c : Velocity) :
      (∫ r, mask s c * (kernel s r * (lap (W c) r * centerVariation (jointLog W) c r))) =
        -∑ i, ∫ r, mask s c * (kernel s r * centerTest W i c r) := by
    simp_rw [integral_const_mul]
    rw [hk.lap_test (smooth_slice hW c) (hp c) (smooth_slice hc c),mul_neg,mul_sum]
    rfl
  simp_rw [h₂]
  have hi' (i : Fin 3) : Integrable (fun c => ∫ r, mask s c * (kernel s r * centerTest W i c r)) :=
    (hj i).integral_prod_left
  rw [integral_neg,integral_finset_sum _ (fun i _ => hi' i)]
  have h := sum_le_sum (s := univ) fun i _ => h₁ i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

end FengWangKac.Rotation
