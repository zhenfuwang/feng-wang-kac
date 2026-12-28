import FengWangKac.KacProcessSeparation

/-! # A scale dependent estimate at the collision diagonal -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

def cost (z : Velocity) : ℝ := 1 + (‖z‖^2)⁻¹

theorem cost_pos (z : Velocity) : 0 < cost z := by unfold cost; positivity

theorem inv_cost (z : Velocity) : ‖z‖⁻¹ ≤ cost z := by
  unfold cost
  rw [← inv_pow]
  nlinarith [sq_nonneg (‖z‖⁻¹ - 1)]

theorem cubic_one (hd : 0 < δ) (he : δ ≤ 1) : 1 ≤ (δ⁻¹)^3 :=
  one_le_pow₀ (one_le_inv₀ hd |>.mpr he)

theorem split_cost (hd : 0 < δ) (he : δ ≤ 1) (z : Velocity) :
    cost z ≤ 2 * (δ⁻¹)^3 + δ * radialCost z := by
  have hc := cubic_one hd he
  have hr := radial_nonneg z
  unfold cost
  by_cases hz : ‖z‖ < 3
  · rcases (norm_nonneg z).eq_or_lt with h|h
    · have hp := mul_nonneg hd.le hr
      rw [← h]
      rw [zero_pow (by decide : 2 ≠ (0:ℕ)),inv_zero,add_zero]
      linarith
    have hh := mul_le_mul_of_nonneg_left (radial_young (inv_nonneg.mpr hd.le) h) hd.le
    rw [← mul_div_assoc,mul_inv_cancel₀ hd.ne',one_div,mul_add,
      pow_succ' δ⁻¹ 3,← mul_assoc δ (δ⁻¹),mul_inv_cancel₀ hd.ne',one_mul] at hh
    rw [radialCost,if_pos hz]
    linarith only [hc,hh]
  have hu : (‖z‖^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  linarith only [hc,hu,mul_nonneg hd.le hr]

theorem drift_bound (hn : 0 < N) (z : Velocity) : ‖pairDrift N z‖ ≤ 4 * cost z := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 2 / (N:ℝ) ≤ 2 := div_le_self (by norm_num) hN
  have he : ‖drift z‖ = 2 * (‖z‖^2)⁻¹ := by
    by_cases hz : z = 0
    · simp [hz,drift]
    rw [drift,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos zero_lt_two,
      abs_of_nonneg (by positivity : 0 ≤ ‖z‖^3)]
    have h := norm_ne_zero_iff.mpr hz
    field_simp
  rw [pairDrift,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/(N:ℝ)),he]
  refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2 * (‖z‖^2)⁻¹)).trans ?_
  unfold cost
  linarith

end FengWangKac.KacProcess
