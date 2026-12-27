import FengWangKac.SharpDifferenceInterpolation
import FengWangKac.SharpSmoothRadius

/-!
# Choice of derivative order and localization radius

The slack in the smoothing exponent pays for the loss from the density
weight. All choices of orders precede the particle count and the sample.
-/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

def radius (h X : ℝ) := h / X^4

structure Scale (q : ℕ) (N h X C : ℝ) : Prop where
  order : 4 ≤ q
  count : 1 ≤ N
  small : 0 < h
  large : h ≤ 1
  inv : h⁻¹ ≤ N
  growth : 1 ≤ X
  slack : N^6 * X^4 ≤ X^q
  constant : 1 ≤ C
  threshold : 2*C ≤ X^2

namespace Scale
variable (a : Scale q N h X C)
include a

theorem q_pos : 0 < q := lt_of_lt_of_le (by decide) a.order
theorem n_pos : 0 < N := zero_lt_one.trans_le a.count
theorem x_pos : 0 < X := zero_lt_one.trans_le a.growth
theorem c_pos : 0 < C := zero_lt_one.trans_le a.constant
theorem r_pos : 0 < radius h X := div_pos a.small (pow_pos a.x_pos _)
theorem r_le : radius h X ≤ 1 :=
  (div_le_self a.small.le (one_le_pow₀ a.growth)).trans a.large

theorem count_bound {m : ℕ} (hm : m ≤ 6) : N^m ≤ X^q :=
  (pow_le_pow_right₀ a.count hm).trans ((le_mul_of_one_le_right
    (pow_pos a.n_pos _).le (one_le_pow₀ a.growth)).trans a.slack)

theorem inv_power : h⁻¹ ≤ X^q :=
  a.inv.trans (by simpa only [pow_one] using a.count_bound (by decide : 1 ≤ 6))

theorem slack_two : X^2 * N^4 ≤ X^(q-2) := by
  have hx := a.x_pos
  have hn := a.n_pos
  apply le_of_mul_le_mul_right _ (pow_pos hx 2)
  rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ q from le_trans (by decide) a.order)]
  refine le_trans ?_ a.slack
  rw [mul_comm (X^2) (N^4),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a.count (by decide)) (by positivity)

end Scale

def factor (n : ℕ) (η : ℝ) := (n:ℝ)^(η/4)

theorem pick_order (hη : 0 < η) :
    ∃ q : ℕ, 4 ≤ q ∧ 6 ≤ η/4 * (q:ℝ) - η := by
  obtain ⟨q,hq⟩ := exists_nat_gt (24/η)
  have ht := (div_lt_iff₀ hη).mp hq
  refine ⟨q+4,by omega,?_⟩
  push_cast
  linarith

theorem pick_scale (hη : 0 < η) (he : η ≤ 1/2) (hq : 4 ≤ q) (hr : 6 ≤ η/4 * (q:ℝ) - η)
    (hC : 1 ≤ C) : ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n →
      Scale q n (smoothingRadius n η) (factor n η) C := by
  have ht := (tendsto_rpow_atTop (by positivity : 0 < η/4)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨n₀,hn₀⟩ := Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_ge_atTop (2*C)))
  refine ⟨n₀,fun n hn h => ?_⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have hx : 1 ≤ factor n η := one_le_rpow hn' (by positivity)
  refine ⟨hq,hn',smoothingRadius_pos hn η,smoothingRadius_le_one hn hη.le,?_,hx,?_,hC,
    (hn₀ n h).trans (le_self_pow₀ hx (by decide))⟩
  · rw [smoothingRadius,← Real.rpow_neg hp.le]
    exact (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : -(-1/2-η) ≤ 1)).trans_eq
      (Real.rpow_one _)
  unfold factor
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast,
    ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hn'
  push_cast
  linarith

theorem radius_factor (hn : 0 < n) (η : ℝ) :
    (radius (smoothingRadius n η) (factor n η))⁻¹ * factor n η ^ 4 =
      (n:ℝ)^((1:ℝ)/2+3*η) := by
  have hp : 0 < (n:ℝ) := by positivity
  unfold radius smoothingRadius factor
  rw [inv_div,← Real.rpow_mul_natCast hp.le,← Real.rpow_sub hp,← Real.rpow_add hp]
  congr 1
  push_cast
  ring

end FengWangKac.Sharp.Difference
