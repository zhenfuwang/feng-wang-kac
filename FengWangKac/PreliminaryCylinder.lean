import FengWangKac.PreliminaryRamp

/-!
# Two starting times for the cylinder estimate

A positive waiting time trades control of the initial gradient for a
factor depending only on the waiting time. With no delay we instead
use the initial value of the upper term.
-/

noncomputable section
open Real Set Metric
open scoped ContDiff

namespace FengWangKac.FisherCeiling

def cylinderConstant (B c I τ : ℝ) : ℝ :=
  if 0 < τ then (max 0 ((B+1+1)/(2*c) * (16*π)) + (B+1+1)/(2*c)) / ramp τ
  else max I ((B+1)/(2*c) * (16*π)) + (B+1)/(2*c)

theorem cylinderConstant_pos {B c : ℝ} (hB : 0 < B) (hc : 0 < c) {I : ℝ} (hI : 0 ≤ I)
    (τ : ℝ) : 0 < cylinderConstant B c I τ := by
  unfold cylinderConstant
  split_ifs with h
  · have := ramp_pos h
    positivity
  · exact add_pos_of_nonneg_of_pos (hI.trans (le_max_left _ _)) (by positivity)

theorem cylinder_from {Z V W : ℝ → Velocity → ℝ} {T K R B c I τ : ℝ}
    (σ : ℝ → Velocity → DiffusionFrame)
    (hT : 0 ≤ T) (hK : 1 ≤ K) (hB : 0 < B) (hc : 0 < c)
    (hI : 0 ≤ I) (hτ : τ ≤ T)
    (hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t))
    (htime : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
      DifferentiableAt ℝ (fun s => V s v) t)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ v, R ≤ ‖v‖ → Z t v = 0)
    (hinit : τ ≤ 0 → ∀ v ∈ closedBall (0 : Velocity) R, Z 0 v ≤ I * K ^ 3)
    (hw : ∀ t ∈ Ioc 0 T, ∀ v, 0 ≤ W t v)
    (hb : ∀ t ∈ Icc 0 T, ∀ v ∈ closedBall (0 : Velocity) R, V t v ∈ Icc 0 (K^2))
    (hle : ∀ t ∈ Ioc 0 T, ∀ v, Z t v ≤ W t v)
    (htop : ∀ t ∈ Ioc 0 T, ∀ v ∈ closedBall (0 : Velocity) R, 0 < Z t v →
      scoreOperator (σ t v) 0 Z t v ≤ B * K * W t v)
    (hlow : ∀ t ∈ Ioc 0 T, ∀ v ∈ closedBall (0 : Velocity) R,
      scoreOperator (σ t v) 0 V t v ≤ -(2*c) * W t v + 16 * π * K ^ 3)
    (v : Velocity) (hvR : ‖v‖ ≤ R) :
    Z T v ≤ cylinderConstant B c I τ * K ^ 3 := by
  unfold cylinderConstant
  split_ifs with h
  · rw [div_mul_eq_mul_div, le_div_iff₀ (ramp_pos h), mul_comm (Z T v)]
    by_cases hn : 0 ≤ Z T v
    · exact (mul_le_mul_of_nonneg_right (ramp_mono hτ) hn).trans <|
        delayed_bound σ hT hK hB hc hz hv hspace htime hsupp hw hb hle htop hlow v hvR
    · exact (mul_nonpos_of_nonneg_of_nonpos (ramp_pos h).le (le_of_not_ge hn)).trans
        (by positivity)
  · exact cylinder_bound σ hT (zero_lt_one.trans_le hK) hB hc hI hz hv hspace htime
      hsupp (hinit (le_of_not_gt h)) hb hle htop hlow v hvR

end FengWangKac.FisherCeiling
