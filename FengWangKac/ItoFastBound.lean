import FengWangKac.ItoSummable

/-! # Weighted summability of fast second-moment errors -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}

def speed (n : ℕ) := (1/16 : ℝ)^n

theorem speed_pos (n : ℕ) : 0 < speed n := by unfold speed; positivity
theorem speed_next (n : ℕ) : speed (n+1) ≤ speed n := by
  rw [speed,speed,pow_succ]
  exact mul_le_of_le_one_right (speed_pos _).le (by norm_num)

theorem speed_summable {f : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, f n ≤ c * speed n) : Summable f := by
  apply Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)).mul_left c)
  rw [Nat.cofinite_eq_atTop]
  exact h.mono fun n hn => (Real.norm_of_nonneg (hp n)).trans_le hn

theorem weighted_speed_summable {f : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, f n ≤ c * speed n) : Summable (fun n => 4^n * f n) := by
  apply Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left c)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hp n))]
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (4:ℝ)^n)).trans_eq ?_
  rw [speed,mul_left_comm,← mul_pow]
  norm_num

end FengWangKac.Ito
