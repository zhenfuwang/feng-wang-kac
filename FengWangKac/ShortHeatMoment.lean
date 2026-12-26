import FengWangKac.ShortHeatEnvelope
import FengWangKac.MomentGrowthGaussian
import FengWangKac.BernsteinProduct

/-!
# Uniform entropy and moment estimates

The weight is the fourth power of the Japanese bracket. Even after a
logarithm is squared the entropy density is bounded by a multiple of
the square root of the heat density. The resulting weighted Gaussian
majorant is independent of the lower endpoint of the time interval.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ShortHeat

open MomentGrowth

variable {s α T : ℝ} {g : Velocity → ℝ}

def weight (x : Velocity) := bracket x ^ 4

theorem weight_pos (x : Velocity) : 0 < weight x := pow_pos (bracket_pos x) _
theorem weight_diff : Differentiable ℝ weight := (power_smooth 4).differentiable (by simp)

theorem weight_gradient (x : Velocity) : ‖gradient weight x‖ ≤ 4 * weight x := by
  have he : gradient weight x = (4 * bracket x ^ 2) • x := by
    apply (toDual ℝ Velocity).injective
    rw [gradient, LinearIsometryEquiv.apply_symm_apply, map_smul]
    ext v
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, toDual_apply]
    simpa only [Nat.cast_ofNat, show (2:ℝ)+2 = 4 by norm_num] using power_first 2 x v
  have hn : ‖x‖ ≤ bracket x ^ 2 := (norm_le_bracket x).trans (by nlinarith [bracket_ge_one x])
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 4 * bracket x ^ 2)).trans_eq
    (by unfold weight; ring)

def rootEnvelope (α T : ℝ) (x : Velocity) :=
  √spread * exp (-(decay α T / 2) * ‖x‖ ^ 2)

def moment (α T : ℝ) (x : Velocity) := weight x * rootEnvelope α T x

theorem moment_integrable (hα : 0 < α) (hT : 0 < T) : Integrable (moment α T) :=
  gaussian_power 4 √spread (half_pos (decay_pos hα hT))

theorem moment_nonneg (α T : ℝ) (x : Velocity) : 0 ≤ moment α T x :=
  mul_nonneg (weight_pos x).le (by unfold rootEnvelope; positivity)

theorem Admissible.root_bound (h : Admissible α g) (hα : 0 < α)
    (hs : 0 < s) (hst : s ≤ T) (x : Velocity) :
    √(flow g s x) ≤ rootEnvelope α T x := by
  refine (sqrt_le_sqrt (h.flow_upper hα hs hst x)).trans_eq ?_
  unfold rootEnvelope
  rw [Real.sqrt_mul spread_pos.le,← Real.exp_half]
  ring_nf

theorem log_root {u : ℝ} (hu : 0 < u) (h₁ : u ≤ 1) :
    |u * log u| ≤ 2 * √u ∧ (log u + 1)^2 * u ≤ 25 * √u := by
  have hl : log u ≤ 0 := log_nonpos hu.le h₁
  have h (r : ℝ) : -r * exp r ≤ 1 := by
    have he := add_one_le_exp (-r)
    rw [exp_neg] at he
    exact (le_div_iff₀ (exp_pos r)).mp (by rw [one_div]; linarith)
  have h₂ := h (log u / 2)
  have h₃ := h (log u / 2 / 2)
  rw [exp_half,exp_log hu] at h₂
  rw [exp_half,exp_half,exp_log hu] at h₃
  have hs := Real.sqrt_pos.mpr hu
  have hs' := Real.sqrt_pos.mpr hs
  have hs1 := Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr h₁)
  constructor
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.le hl)]
    have hv := mul_le_mul_of_nonneg_right h₂ hs.le
    rw [mul_assoc, ← sq, Real.sq_sqrt hu.le] at hv
    linarith
  · have hb : |(log u + 1) * √√u| ≤ 5 := by
      rw [abs_le]
      constructor <;> linarith [mul_nonpos_of_nonpos_of_nonneg hl hs'.le]
    have he := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,mul_pow, Real.sq_sqrt hs.le] at he
    have hv := mul_le_mul_of_nonneg_right he hs.le
    rw [mul_assoc, ← sq, Real.sq_sqrt hu.le] at hv
    linarith

def entropy (g : Velocity → ℝ) (s : ℝ) (x : Velocity) :=
  weight x * (flow g s x * log (flow g s x))

theorem Admissible.entropy_bound (h : Admissible α g) (hα : 0 < α)
    (hs : 0 < s) (hst : s ≤ T) (x : Velocity) :
    ‖entropy g s x‖ ≤ 2 * moment α T x := by
  unfold entropy moment
  rw [norm_mul, Real.norm_of_nonneg (weight_pos x).le, Real.norm_eq_abs, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left
    ((log_root (h.flow_pos hs x) (h.flow_le_one hα hs x)).1.trans
      (mul_le_mul_of_nonneg_left (h.root_bound hα hs hst x) zero_lt_two.le)) (weight_pos x).le

end FengWangKac.ShortHeat
