import FengWangKac.SharpCommonWeight

/-!
# Small relative velocities under a Gaussian tail and a Hardy bound

Interpolating the two pointwise majorants before integrating avoids
any Sobolev embedding. On a ball of radius twice the separation scale,
the twelfth velocity moment absorbs the weight in the metric.
-/

noncomputable section
open MeasureTheory Real Set Metric
namespace FengWangKac.Sharp.Cross

variable {c M I d : ℝ} {s : Velocity → ℝ}

def Hardy (s : Velocity → ℝ) (I : ℝ) : Prop :=
  ∀ v : Velocity, Integrable (fun w => (‖w-v‖^2)⁻¹ * s w) ∧
    (∫ w, (‖w-v‖^2)⁻¹ * s w) ≤ I

def tailCost (c M : ℝ) (k : ℕ) := exp (c + (k:ℝ)^2 / (4*c)) * M

theorem tail_moment (ht : Common.Tail s c M) (hc : 0 < c) (hm : Measurable s)
    (hs : ∀ v, 0 ≤ s v) {k : ℕ} (hk : 0 < k) :
    Integrable (fun v => bracket v^k * s v) ∧
    (∫ v, bracket v^k * s v) ≤ tailCost c M k := by
  have hm' : Measurable bracket := by unfold bracket; fun_prop
  have he := ht.test hc hm hs (show (0:ℝ) < k by positivity) hm' (A := 1)
    (fun v => by rw [one_mul,abs_of_pos (bracket_pos _)]; linarith only [add_one_le_exp (bracket v)])
  have hi := he.int
  have hb := he.bound
  simp only [Real.rpow_natCast,mul_one,abs_of_pos (bracket_pos _)] at hi hb
  exact ⟨hi,hb⟩

theorem Hardy.small_mass (h : Hardy s I) (hs : ∀ v, 0 ≤ s v) (hi : Integrable s)
    (v : Velocity) :
    (∫ w in closedBall v (2*d), s w) ≤ (2*d)^2 * I := by
  rw [← integral_indicator measurableSet_closedBall]
  refine (integral_mono_ae (hi.indicator measurableSet_closedBall)
    ((h v).1.const_mul ((2*d)^2)) ?_).trans ?_
  · filter_upwards [ae_velocity_ne v] with w hw
    have hn : 0 < ‖w-v‖^2 := pow_pos (norm_sub_pos_iff.mpr hw.symm) _
    by_cases hx : w ∈ closedBall v (2*d)
    · rw [indicator_of_mem hx,← mul_assoc]
      rw [mem_closedBall,dist_eq_norm] at hx
      exact le_mul_of_one_le_left (hs _) (by rw [← div_eq_mul_inv,one_le_div hn]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    rw [indicator_of_notMem hx]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hn.le) (hs w))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h v).2 (sq_nonneg _)

theorem interpolate {r x : ℝ} (hr : 0 < r) :
    x^3 * r⁻¹ ≤ √r * ((r^2)⁻¹ + x^12) := by
  let y := √r * x^3
  have he : y ≤ 1 + y^4 := by
    rcases le_total y 1 with hy|hy
    · exact hy.trans (le_add_of_nonneg_right (by positivity))
    exact (le_self_pow₀ hy (by decide : 4 ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  have hy : y^4 = r^2 * x^12 := by
    unfold y
    rw [mul_pow,show (√r)^4 = ((√r)^2)^2 by ring,sq_sqrt hr.le]
    ring
  rw [hy] at he
  have hu := mul_le_mul_of_nonneg_left he (sqrt_nonneg r)
  unfold y at hu
  rw [← mul_assoc,← sq,sq_sqrt hr.le] at hu
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  convert hu using 1 <;> field_simp

theorem local_kernel {v w : Velocity} (hd' : 2*d ≤ 1) (hw : ‖w-v‖ ≤ 2*d) :
    bracket v^3 * ‖w-v‖⁻¹ ≤ √(2*d) * ((‖w-v‖^2)⁻¹ + (2:ℝ)^12 * bracket w^12) := by
  have hx : bracket v ≤ 2 * bracket w := by
    have he := bracket_le_dist_add v w
    rw [norm_sub_rev] at he
    linarith only [he,hw,hd',bracket_ge_one w]
  rcases (norm_nonneg (w-v)).eq_or_lt with hr|hr
  · rw [← hr]
    simp only [inv_zero,mul_zero]
    positivity
  refine (interpolate hr).trans (mul_le_mul (sqrt_le_sqrt hw)
    (add_le_add le_rfl ?_) (by positivity) (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (bracket_pos _).le hx _

end FengWangKac.Sharp.Cross
