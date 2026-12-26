import FengWangKac.PreliminaryMoment

/-!
# Time-dependent radius for the entropy estimate

Writing s = 1+t, we choose R with R^10 = s. Then the fifth moment
squared costs at most one power of R and the coefficient of dissipation
costs only six powers. At large radii this is absorbed by s. At bounded
radii monotonicity controls the weighted time derivative directly.
-/

noncomputable section
open Real

namespace FengWangKac.MomentEntropyDecay

variable {A B R H H₀ D M N : ℝ}

private theorem moment_bound (hB : 0 < B) (hr : 1 ≤ R)
    (hm : M ^ 20 ≤ N) (hn : N ≤ B * R ^ 10) : M ^ 2 ≤ (1 + B) * R := by
  have hp := zero_lt_one.trans_le hr
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,mul_pow]
  have hb : B ≤ (1 + B) ^ 10 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right hB.le) (by decide))
  exact hm.trans (hn.trans (mul_le_mul_of_nonneg_right hb (by positivity)))

private theorem main_coefficient (hA : 0 < A) (hB : 0 < B) (hr : 1 ≤ R)
    (hm : M ^ 20 ≤ N) (hn : N ≤ B * R ^ 10) (hx : 3 * A * (1+B) ≤ R) :
    3 * A * R ^ 5 * M ^ 2 ≤ R ^ 10 := by
  have hp := zero_lt_one.trans_le hr
  calc
    _ ≤ 3 * A * R ^ 5 * ((1+B) * R) :=
      mul_le_mul_of_nonneg_left (moment_bound hB hr hm hn) (by positivity)
    _ = 3 * A * (1+B) * R ^ 6 := by ring
    _ ≤ R * R ^ 6 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = R ^ 7 := by ring
    _ ≤ _ := pow_le_pow_right₀ hr (by decide)

private theorem tail_coefficient (hA : 0 < A) (hB : 0 < B) (hr : 1 ≤ R)
    (hn : N ≤ B * R ^ 10) :
    (R ^ 10) ^ 2 * (3 * (A / R ^ 98 * (1 + N))) ≤ 3 * A * (1+B) := by
  have hp := zero_lt_one.trans_le hr
  have he : 1 + N ≤ (1+B) * R ^ 10 := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hr) hn
  calc
    _ ≤ (R ^ 10) ^ 2 * (3 * (A / R ^ 98 * ((1+B) * R ^ 10))) := by gcongr
    _ = 3 * A * (1+B) * R ^ 30 / R ^ 98 := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity))

def rate (A B H₀ : ℝ) := 3 * |H₀| * (3 * A * (1+B)) ^ 20 + 3 * A * (1+B)

theorem rate_pos (hA : 0 < A) (hB : 0 < B) (H₀ : ℝ) : 0 < rate A B H₀ := by
  unfold rate
  positivity

private theorem estimate_at_radius (hA : 0 < A) (hB : 0 < B) (hr : 1 ≤ R)
    (hH : H ≤ H₀) (hd : 0 ≤ D) (hm : M ^ 20 ≤ N) (hn : N ≤ B * R ^ 10)
    (he : H ≤ A * R ^ 5 * M ^ 2 * D + A / R ^ 98 * (1 + N)) :
    (R ^ 10) ^ 2 * (3 * H - R ^ 10 * D) ≤ rate A B H₀ := by
  have hp := zero_lt_one.trans_le hr
  unfold rate
  by_cases hx : 3 * A * (1+B) ≤ R
  · have ht := mul_le_mul_of_nonneg_right (main_coefficient hA hB hr hm hn hx) hd
    have ht' : 3 * H - R ^ 10 * D ≤ 3 * (A / R ^ 98 * (1 + N)) := by
      linarith only [he,ht]
    exact (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)).trans
      ((tail_coefficient hA hB hr hn).trans (le_add_of_nonneg_left (by positivity)))
  · have ht : 3 * H - R ^ 10 * D ≤ 3 * |H₀| :=
      (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left
        (hH.trans (le_abs_self _)) (by norm_num))
    rw [← pow_mul,mul_comm (R ^ (10 * 2))]
    exact (mul_le_mul ht (pow_le_pow_left₀ hp.le (le_of_not_ge hx) _)
      (by positivity) (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem estimate {s : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 1 ≤ s)
    (hH : H ≤ H₀) (hd : 0 ≤ D) (hm : M ^ 20 ≤ N) (hn : N ≤ B * s)
    (he : ∀ R : ℝ, 1 ≤ R → H ≤ A * R ^ 5 * M ^ 2 * D + A / R ^ 98 * (1 + N)) :
    s ^ 2 * (3 * H - s * D) ≤ rate A B H₀ := by
  let R := s ^ (((10:ℕ):ℝ)⁻¹)
  have hr : 1 ≤ R := Real.one_le_rpow hs (by positivity)
  have hp : R ^ 10 = s := Real.rpow_inv_natCast_pow (zero_lt_one.trans_le hs).le (by decide)
  rw [← hp] at hn ⊢
  exact estimate_at_radius hA hB hr hH hd hm hn (he R hr)

end FengWangKac.MomentEntropyDecay
