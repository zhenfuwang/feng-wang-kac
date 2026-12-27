import FengWangKac.BoltzmannWindowEstimate

/-! # The logarithmic truncation and its deficit under energy splitting -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}

def psi (R x : ℝ) := x * max 0 (log (x / R^2))
def shareDeficit (R U x : ℝ) := x * log (U / R^2) - psi R x

theorem psi_nonneg (R : ℝ) (hx : 0 ≤ x) : 0 ≤ psi R x :=
  mul_nonneg hx (le_max_left _ _)

theorem psi_zero (hR : 0 < R) (hx : 0 ≤ x) (he : x ≤ R^2) : psi R x = 0 := by
  have ht := log_nonpos (div_nonneg hx (sq_nonneg R))
    ((div_le_one (by positivity : 0 < R^2)).mpr he)
  rw [psi,max_eq_left ht,mul_zero]

theorem psi_upper (hR : 1 ≤ R) (hx : 0 ≤ x) : psi R x ≤ x^2 := by
  rcases le_or_gt x (R^2) with h|h
  · rw [psi_zero (by linarith) hx h]
    exact sq_nonneg _
  have hp : 0 < x/R^2 := div_pos ((sq_nonneg R).trans_lt h) (by positivity)
  rw [psi,sq x]
  apply mul_le_mul_of_nonneg_left _ hx
  exact max_le hx ((log_le_sub_one_of_pos hp).trans ((sub_le_self _ zero_le_one).trans
    (div_le_self hx (by nlinarith))))

theorem shareDeficit_eq (hR : 0 < R) (hu : 0 < U) (hx : 0 ≤ x) :
    shareDeficit R U x = x * min (log (U/R^2)) (log (U/x)) := by
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx,shareDeficit,psi]
  have he : log (U/x) = log (U/R^2) - log (x/R^2) := by
    rw [log_div hu.ne' hx.ne',log_div hu.ne' (pow_pos hR 2).ne',
      log_div hx.ne' (pow_pos hR 2).ne']
    ring
  rw [shareDeficit,psi,← mul_sub,he]
  congr 1
  grind

theorem shareDeficit_lower (hR : 0 < R) (hu : 2*R^2 ≤ U) (hx : 0 ≤ x) (he : x ≤ U) :
    x * (U-x) ≤ 2 * U * shareDeficit R U x := by
  have hp : 0 < U := lt_of_lt_of_le (by positivity) hu
  rw [shareDeficit_eq hR hp hx]
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have h₁ : 1/2 ≤ log (U/R^2) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos hp (by positivity : 0 < R^2)))
    rw [inv_div]
    have ht : R^2/U ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  have h₂ := one_sub_inv_le_log_of_pos (div_pos hp h)
  rw [inv_div] at h₂
  have ht : (U-x)/(2*U) ≤ min (log (U/R^2)) (log (U/x)) := by
    apply le_min
    · exact ((div_le_iff₀ (by positivity : 0 < 2*U)).mpr (by linarith :
        U-x ≤ 1/2 * (2*U))).trans h₁
    refine le_trans ?_ h₂
    field_simp
    linarith
  have hm := (div_le_iff₀ (by positivity : 0 < 2*U)).mp ht
  linarith only [mul_le_mul_of_nonneg_left hm hx]

theorem shareDeficit_small (hR : 0 < R) (hu : 0 < U) (hx : 0 ≤ x) :
    shareDeficit R U x ≤ U - x := by
  rw [shareDeficit_eq hR hu hx]
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact sub_nonneg.mpr hu.le
  refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    (log_le_sub_one_of_pos (div_pos hu h))) hx).trans_eq ?_
  rw [mul_sub,mul_div_cancel₀ _ h.ne',mul_one]

theorem shareDeficit_sqrt (hR : 0 < R) (hu : 0 < U) (hx : 0 ≤ x) :
    shareDeficit R U x ≤ 2 * √(U*x) := by
  rw [shareDeficit_eq hR hu hx]
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have ht := log_le_sub_one_of_pos (sqrt_pos.mpr (div_pos hu h))
  rw [log_sqrt (div_pos hu h).le] at ht
  refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    (by linarith : log (U/x) ≤ 2 * √(U/x))) hx).trans_eq ?_
  rw [sqrt_div hu.le,sqrt_mul hu.le]
  have hh := sqrt_pos.mpr h
  field_simp
  rw [sq_sqrt hx]

end FengWangKac.Boltzmann
