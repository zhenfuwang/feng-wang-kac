import FengWangKac.RotationAngularTest
import FengWangKac.RotationCommutation
import FengWangKac.RotationKernelBound

/-!
# The relative contribution to the Fisher derivative

The angular remainder is nonnegative after summation. Each of the
three boundary errors is controlled by the uncut dissipation density.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.Rotation

variable {F : Velocity → ℝ} {s L : ℝ}

def angularLoss (F : Velocity → ℝ) (r : Velocity) :=
  F r * angularEnergy (logDensity F) r / ‖r‖^3

theorem angularLoss_nonneg (hp : ∀ x, 0 < F x) (r : Velocity) : 0 ≤ angularLoss F r :=
  div_nonneg (mul_nonneg (hp r).le (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

theorem angularLoss_bound (hp : ∀ x, 0 < F x) (i : Fin 3) (r : Velocity)
    {b : ℝ} (hb : b ≤ (‖r‖^3)⁻¹) :
    F r * (b * X i (logDensity F) r ^ 2) ≤ angularLoss F r := by
  have hi : (X i (logDensity F) r)^2 ≤ angularEnergy (logDensity F) r :=
    single_le_sum (f := fun j => (X j (logDensity F) r)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [angularLoss,div_eq_mul_inv,mul_assoc,mul_comm (angularEnergy _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hb hi (sq_nonneg _) (by positivity)) (hp r).le

private theorem relative_component (hs : 0 < s)
    (hL : ∀ x, ‖gradient (massCutoff s) x‖ ≤ L)
    (hF : ContDiff ℝ ∞ F) (hp : ∀ x, 0 < F x) (hi : Integrable (angularLoss F))
    (i : Fin 3) :
    39/40 * (∫ r, shell s r * (F r * (angularEnergy (X i (logDensity F)) r -
      12/5 * (X i (logDensity F) r)^2))) - 40 * L^2 * (∫ r, angularLoss F r) ≤
    ∫ r, kernel s r * (F r * X i (logDensity F) r * X i (variation (logDensity F)) r) := by
  have hl : ContDiff ℝ ∞ (logDensity F) := hF.log fun x => (hp x).ne'
  let Y := X i (logDensity F)
  have hy := X_smooth i hl
  have hk := kernel_weight hs
  have ha : Continuous (angularEnergy Y) :=
    continuous_finset_sum _ fun j _ => (X_smooth j hy).continuous.pow 2
  have hb := (shell_weight hs).int_mul (hF.continuous.mul
    (ha.sub ((continuous_const (y := (12/5:ℝ))).mul (hy.continuous.pow 2))))
  simp_rw [X_variation hl]
  rw [variation_ibp hk.smooth hk.compact hF hp hy,← integral_const_mul,
    ← integral_const_mul,← integral_sub (hb.const_mul _) (hi.const_mul _)]
  refine integral_mono ((hb.const_mul _).sub (hi.const_mul _))
    (variationCost_integrable hk.smooth hk.compact hF.continuous hy) fun r => ?_
  have h₁ := mul_le_mul_of_nonneg_left (relative_cost hs Y r (hL r)) (hp r).le
  have h₂ := mul_le_mul_of_nonneg_left (angularLoss_bound hp i r (core_le hs r)) (sq_nonneg L)
  dsimp only [Y] at *
  linarith only [h₁,h₂]

theorem relative_integral (hs : 0 < s) (hL : ∀ x, ‖gradient (massCutoff s) x‖ ≤ L)
    (hF : ContDiff ℝ ∞ F) (hp : ∀ x, 0 < F x) (he : ∀ x, F (-x) = F x)
    (hi : Integrable (angularLoss F)) :
    (∫ r, kernel s r * (lap F r * variation (logDensity F) r)) ≤
      120 * L^2 * (∫ r, angularLoss F r) := by
  have hl : ContDiff ℝ ∞ (logDensity F) := hF.log fun x => (hp x).ne'
  rw [(kernel_weight hs).lap_test hF hp (variation_smooth hl)]
  have h := sum_le_sum (s := univ) fun i _ => relative_component hs hL hF hp hi i
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have ha := (shell_weight hs).angular_remainder hF hp he
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,ha]

end FengWangKac.Rotation
