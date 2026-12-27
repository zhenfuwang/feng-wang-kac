import FengWangKac.SharpDifferenceComparison

/-! # A single difference majorant for all pairs of velocities -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

def majorant (s : Velocity → ℝ) (φ : Velocity → Velocity) (q : ℕ) (R N C D : ℝ)
    (v : Velocity) :=
  R⁻¹ * ((‖φ v‖ + thin s N C v) + D * (2*C/N^2 + averageSize s φ q R v))

theorem majorant_pieces (a : Scale q N h X C) (hD : 0 < D)
    (s : Velocity → ℝ) (φ : Velocity → Velocity) (v : Velocity) :
    let R := radius h X
    let W := majorant s φ q R N C D v
    0 ≤ W ∧ R⁻¹ * ‖φ v‖ ≤ W ∧ thin s N C v ≤ W ∧
      R⁻¹ * (D * (2*C/N^2 + averageSize s φ q R v)) ≤ W := by
  intro R W
  have hr : 0 < R := a.r_pos
  have he : 1 ≤ R⁻¹ := one_le_inv₀ hr |>.mpr a.r_le
  have hC := a.c_pos
  have hi := thin_nonneg s N C v
  have hj := average_nonneg s φ q R v
  have hk : 0 ≤ D * (2*C/N^2 + averageSize s φ q R v) := by positivity
  unfold W majorant
  refine ⟨by positivity,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hi).trans
      (le_add_of_nonneg_right hk)) (by positivity)
  · exact (le_mul_of_one_le_left hi he).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right hk)) (by positivity))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem all_pairs (a : Scale q N h X C) (b : Control s φ q h X C)
    (hD : 0 < D) (hi : Interpolation q D) (v w : Velocity) :
    let W := majorant s φ q (radius h X) N C D
    ‖φ v - φ w‖ ≤ ‖v-w‖ * (W v + W w) := by
  intro W
  obtain ⟨hv,pv,tv,gv⟩ := majorant_pieces a hD s φ v
  obtain ⟨hw,pw,tw,gw⟩ := majorant_pieces a hD s φ w
  rcases le_total (radius h X) ‖v-w‖ with hd|hd
  · apply (norm_sub_le _ _).trans
    have he : 1 ≤ ‖v-w‖ * (radius h X)⁻¹ := by rw [← div_eq_mul_inv,one_le_div a.r_pos]; exact hd
    apply (le_mul_of_one_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) he).trans
    rw [mul_assoc,mul_add (radius h X)⁻¹]
    exact mul_le_mul_of_nonneg_left (add_le_add pv pw) (norm_nonneg _)
  by_cases h₁ : Good s q X v
  · have hc : w ∈ closedBall v (radius h X) := by rw [mem_closedBall,dist_comm,dist_eq_norm]; exact hd
    exact (good_difference a b hD hi h₁ hc).trans
      (mul_le_mul_of_nonneg_left (gv.trans (le_add_of_nonneg_right hw)) (norm_nonneg _))
  by_cases h₂ : Good s q X w
  · have hc : v ∈ closedBall w (radius h X) := by rw [mem_closedBall,dist_eq_norm]; exact hd
    rw [norm_sub_rev,norm_sub_rev v]
    exact (good_difference a b hD hi h₂ hc).trans
      (mul_le_mul_of_nonneg_left (gw.trans (le_add_of_nonneg_left hv)) (norm_nonneg _))
  exact (sparse a b h₁ h₂).trans (mul_le_mul_of_nonneg_left (add_le_add tv tw) (norm_nonneg _))

end FengWangKac.Sharp.Difference
