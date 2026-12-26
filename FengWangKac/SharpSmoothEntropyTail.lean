import FengWangKac.SharpSmoothEntropyShift

/-!
# Entropy transfer with an explicit large-ratio remainder

The coefficient 6/(r-1) makes the power tail contribute at most
a constant times N^(-3), uniformly over positive particle counts.
-/

noncomputable section
open Real

namespace FengWangKac.Sharp

variable {a b n r : ℝ}

def cutoffSlope (r : ℝ) := 6 / (r-1)

theorem cutoffSlope_pos (hr : 1 < r) : 0 < cutoffSlope r :=
  div_pos (by norm_num) (sub_pos.mpr hr)

theorem entropy_above_cutoff (ha : 0 ≤ a) (hn : 1 ≤ n) (hr : 1 < r)
    (hx : cutoffSlope r * log n < log a) :
    entropyRemainder a ≤ (2/(r-1) / n^3) * a^r := by
  have h₀ := (mul_nonneg (cutoffSlope_pos hr).le (log_nonneg hn)).trans_lt hx
  have hp : 0 < a := ha.lt_of_ne' (by intro h; simp [h] at h₀)
  have ha' := (Real.log_pos_iff hp.le).mp h₀
  have hd := sub_pos.mpr hr
  have hn' := zero_lt_one.trans_le hn
  let d := (r-1)/2
  have hd' : 0 < d := by unfold d; positivity
  have he : n^3 ≤ exp (d * log a) := by
    rw [← Real.log_le_iff_le_exp (pow_pos hn' 3),Real.log_pow]
    unfold cutoffSlope at hx
    unfold d
    field_simp at hx
    norm_num
    linarith
  have hb : d * log a ≤ exp (d * log a) := by linarith only [add_one_le_exp (d*log a)]
  have hw := mul_le_mul_of_nonneg_left
    (mul_le_mul he hb (mul_pos hd' h₀).le (exp_pos _).le) hp.le
  rw [← Real.exp_add,show d * log a + d * log a = (r-1)*log a by unfold d;ring,
    mul_comm (r-1),Real.exp_mul,Real.exp_log hp,mul_comm a (a ^ (r-1)),← Real.rpow_add_one hp.ne'] at hw
  rw [sub_add_cancel] at hw
  have ht : entropyRemainder a ≤ a * log a := by unfold entropyRemainder;linarith
  refine ht.trans ?_
  unfold d at hw
  field_simp
  linarith only [hw]

theorem entropy_transfer_scalar (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 1 ≤ n) (hr : 1 < r) :
    entropyRemainder a ≤ 50*entropyRemainder b +
      6*(1+cutoffSlope r*log n)*((a-b)^2/(1+b)) + (2/(r-1) / n^3)*a^r := by
  have ht := mul_nonneg (cutoffSlope_pos hr).le (log_nonneg hn)
  have hp := zero_lt_one.trans_le hn
  have hd := sub_pos.mpr hr
  rcases le_or_gt (log a) (cutoffSlope r * log n) with hx | hx
  · exact (entropy_log_cutoff ha hb ht hx).trans (le_add_of_nonneg_right (by positivity))
  have he := entropyRemainder_nonneg hb
  exact (entropy_above_cutoff ha hn hr hx).trans (le_add_of_nonneg_left (by positivity))

end FengWangKac.Sharp
