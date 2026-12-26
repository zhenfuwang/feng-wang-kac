import FengWangKac.SharpSmoothGhostMoment
import FengWangKac.SharpSmoothGhostYoung

/-!
# A weighted sign moment with no denominators

Averaging over all signs before integrating the random weights
leaves only the first power of each weight on the right.
-/

noncomputable section
open Real Finset
namespace FengWangKac.Sharp.Ghost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n r : ℕ} {a : ℝ}

theorem weighted_sign (u : Fin n → E) {R : Mask n → ℝ} (hR : ∀ s, 0 ≤ R s)
    (ha : 0 ≤ a) (hr : 0 < r) (h : a + (r:ℝ)⁻¹ ≤ 1) :
    (∑ s, (R s)^a * ‖partialSum u univ s‖^2) ≤
      ∑ s, (R s + 1 + signConstant r) * (∑ i, ‖u i‖^2) := by
  let w := ∑ i, ‖u i‖^2
  have hw : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  rcases hw.eq_or_lt with hz|hw
  · have he (i : Fin n) : u i = 0 := by
      have hi : ‖u i‖^2 ≤ w := single_le_sum (f := fun j => ‖u j‖^2)
        (fun j _ => sq_nonneg _) (mem_univ i)
      exact norm_eq_zero.mp (by nlinarith)
    simp [partialSum,term,he]
  have hm := sign_moment u r univ
  have hq : (∑ s, (‖partialSum u univ s‖^2)^r) / w^r ≤ count n * signConstant r :=
    (div_le_iff₀ (by positivity)).mpr hm
  refine (sum_le_sum (s := univ) fun s _ =>
    absorb_scaled (hR s) (sq_nonneg ‖partialSum u univ s‖) hw ha hr h).trans ?_
  simp only [sum_add_distrib,← sum_mul,← sum_div,sum_const,card_univ,nsmul_eq_mul]
  unfold count at hq
  rw [add_mul _ ((Fintype.card (Mask n):ℝ) * signConstant r)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq hw.le)

end FengWangKac.Sharp.Ghost
