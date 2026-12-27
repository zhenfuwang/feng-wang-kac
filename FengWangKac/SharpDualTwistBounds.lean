import FengWangKac.SharpDualTwistField
import FengWangKac.SharpDualTwistCost

/-! # Comparing the skew field and its affine charge to the same block sum -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


variable {a : ℝ} {Z : Configuration k → ℝ}

theorem charge_bound [IsProbabilityMeasure μ] (hc : Continuous φ)
    (hb : Integrable (fun w => bracket w^2) μ) (d : Layout N n k) (V : Configuration N) :
    ‖twistCharge μ φ (passive (trailing d) V)‖^2 ≤ n *
      twistBlock μ φ (V ∘ Layout.first d) (V ∘ Layout.second d) := by
  simp only [twistCharge,trailing_first,trailing_second,twistBlock_eq hc hb,modeSum]
  refine (norm_sum_square _).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => pullback_dual _ _) (by positivity)

theorem sampleCost_bound [IsProbabilityMeasure μ] (hc : Continuous φ)
    (hb : Integrable (fun w => bracket w^2) μ) (d : Layout N n k)
    (a : ℝ) (Z : Configuration k → ℝ) (V : Configuration N) (hv : 0 ≤ R V) :
    sampleCost (trailing d) R a Z (twistCharge μ φ) V ≤
      n * weightedBlock d μ φ R a Z V := by
  rw [sampleCost,trailing_active,weightedBlock]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (charge_bound hc hb d V)
    (sq_nonneg _)) (Real.rpow_nonneg hv a)).trans_eq (by ring)

theorem twistField_bound [IsProbabilityMeasure μ] (hc : Continuous φ)
    (hb : Integrable (fun w => bracket w^2) μ) (d : Layout N n k)
    (hn : 0 < N) (hk : N ≤ 4*k) (a : ℝ) (V : Configuration N) (hv : 0 ≤ R V)
    (he : 0 < ell (V ∘ Layout.last d)) :
    expense R a (twistField d μ φ) V ≤ 64 * weightedBlock d μ φ R a multiplier V := by
  rw [expense,twistField,cost_place,leading_active,← twistBlock_eq hc hb,weightedBlock]
  have ht : inverseCube V ≤ 64 * multiplier (V ∘ Layout.last d)^2 :=
    inverseCube_reserve hn hk (Layout.reserve d) V he
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
    (block_nonneg _ _ _ _)) (Real.rpow_nonneg hv _)).trans_eq (by ring)

theorem sampleCost_measurable {q : Configuration n → AffineMode}
    (e : Split N n k) (a : ℝ) (hr : Measurable R) (hz : Measurable Z) (hq : Measurable q) :
    Measurable (sampleCost e R a Z q) :=
  (hr.pow_const a).mul (((hz.comp (active_smooth e).continuous.measurable).pow_const 2).mul
    ((hq.comp (passive_smooth e).continuous.measurable).norm.pow_const 2))

end FengWangKac.Sharp.DualFlux
