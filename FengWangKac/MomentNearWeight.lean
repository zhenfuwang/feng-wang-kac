import FengWangKac.MomentNearBasic

/-!
# Short relative speeds and the two polynomial weights

The difference of powers supplies a factor of the relative speed.
One copy cancels the singularity in the quadratic form. On the
support of the cutoff the two brackets differ by at most four.
-/

noncomputable section
open Real
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

def nearFactor (n : ℕ) := 4 * ((n:ℝ) + 2)^2 * (5^(n+1))^2

theorem nearFactor_pos (n : ℕ) : 0 < nearFactor n := by
  unfold nearFactor
  positivity

def nearDifference (n : ℕ) (v w : Velocity) :=
  fluxCutoff 2 (v-w) * (bracket v ^ (n+2) - bracket w ^ (n+2))

private theorem scalar {r s t : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 0 < t) (hu : t ≤ 4) (hd : |r-s| ≤ t) (n : ℕ) :
    (r ^ (n+2) - s ^ (n+2)) ^ 2 * (r^2 / t) ≤
      nearFactor n * (r^(n+4) * s^(n+1)) := by
  have hr' := zero_lt_one.trans_le hr
  have hs' := zero_lt_one.trans_le hs
  have h : |r^(n+2) - s^(n+2)| ≤ |r-s| * ((n+2:ℕ):ℝ) * max |r| |s| ^ (n+1) :=
    abs_pow_sub_pow_le r s (n+2)
  rw [abs_of_pos hr',abs_of_pos hs',Nat.cast_add,Nat.cast_ofNat] at h
  have h₁ : max r s ≤ 5*r := max_le (by linarith) (by linarith [(abs_le.mp hd).1])
  have h₂ : max r s ≤ 5*s := max_le (by linarith [(abs_le.mp hd).2]) (by linarith)
  have hp : 0 < max r s := lt_max_of_lt_left hr'
  have hm := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity))
  have hb := mul_le_mul (hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le h₁ _) (by positivity)))
    (hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₂ _) (by positivity)))
    (abs_nonneg _) (by positivity)
  rw [← sq, sq_abs] at hb
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ r^2/t)).trans ?_
  calc
    _ = (t * ((n:ℝ)+2)^2 * (5^(n+1))^2) * (r^(n+3) * s^(n+1)) := by
      rw [mul_pow, mul_pow, show n+3 = n+1+2 by omega, pow_add r (n+1) 2]
      field_simp
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by omega : n+3 ≤ n+4))
        (by positivity)) (by positivity) (nearFactor_pos _).le

theorem near_weight (n : ℕ) (v w : Velocity) :
    let p := nearDifference n v w • v
    ⟪p,coulomb (v-w) p⟫_ℝ ≤
      nearFactor n * (bracket v^(n+4) * bracket w^(n+1)) := by
  intro p
  have hb := nearFactor_pos n
  have hv := bracket_pos v
  have hw := bracket_pos w
  by_cases hn : v = w
  · rw [hn,sub_self,coulomb_zero,inner_zero_right]
    positivity
  by_cases hh : 2*2 ≤ bracket (v-w)
  · simp only [p,nearDifference,fluxCutoff_zero zero_lt_two hh,zero_mul,zero_smul,inner_zero_left]
    positivity
  have ht := norm_sub_pos_iff.mpr hn
  have hr : ‖v-w‖ ≤ 4 := (norm_le_bracket _).trans (by linarith)
  have hd : |bracket v - bracket w| ≤ ‖v-w‖ := by
    have h := bracket_le_dist_add w v
    rw [norm_sub_rev] at h
    exact abs_le.mpr ⟨by linarith, by linarith [bracket_le_dist_add v w]⟩
  refine le_trans ?_ (scalar (bracket_ge_one v) (bracket_ge_one w) ht hr hd n)
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)).trans ?_))
  have hp : ‖p‖ ≤ |bracket v^(n+2) - bracket w^(n+2)| * bracket v := by
    unfold p
    rw [norm_smul, Real.norm_eq_abs, nearDifference, abs_mul,
      abs_of_nonneg (fluxCutoff_nonneg _ _)]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (fluxCutoff_le_one _ _))
      (norm_le_bracket _) (norm_nonneg _) (by positivity)
  rw [← mul_div_assoc, ← sq]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) ht.le).trans_eq ?_
  rw [mul_pow, sq_abs, mul_div_assoc]

end FengWangKac.MomentGrowth
