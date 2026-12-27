import FengWangKac.BoltzmannCorrectionTail

/-! # Logarithmic radius and comparison of both tails with the particle rate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}

def radiusScale (a : ℝ) := (log 2)⁻¹ + 8/a
def hardRadius (a : ℝ) (n : ℕ) := √(radiusScale a * log n)

theorem radiusScale_pos (ha : 0 < a) : 0 < radiusScale a :=
  add_pos (inv_pos.mpr (log_pos (by norm_num))) (by positivity)

theorem log_particles (hn : 2 ≤ n) : log 2 ≤ log n :=
  log_le_log (by norm_num) (by exact_mod_cast hn)

theorem log_particles_pos (hn : 2 ≤ n) : 0 < log n :=
  (log_pos (by norm_num : (1:ℝ) < 2)).trans_le (log_particles hn)

theorem hardRadius_lower (ha : 0 < a) (hn : 2 ≤ n) : 1 ≤ hardRadius a n := by
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  have hp := log_particles_pos hn
  rw [hardRadius,Real.one_le_sqrt]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (log 2)⁻¹ ≤ radiusScale a from le_add_of_nonneg_right (by positivity)) hp.le)
  rw [inv_mul_eq_div,one_le_div hh]
  exact log_particles hn

theorem hardRadius_power (ha : 0 < a) (hn : 2 ≤ n) (γ : ℝ) :
    hardRadius a n ^ γ = radiusScale a ^ (γ/2) * (log n) ^ (γ/2) := by
  have hp := (log_particles_pos hn).le
  have hr := (radiusScale_pos ha).le
  rw [hardRadius,sqrt_eq_rpow,← Real.rpow_mul (mul_nonneg hr hp),
    show 1/2*γ = γ/2 by ring,Real.mul_rpow hr hp]

theorem rate_of_exponent {z : ℝ} (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1)
    (hz : log n ≤ z) : exp (-z) ≤ (n:ℝ)^(-kappa s) := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_def_of_pos h,exp_le_exp,mul_neg,neg_le_neg_iff]
  exact (mul_le_of_le_one_right (log_particles_pos hn).le (kappa_le hs hs')).trans hz

theorem exponential_rate (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1) :
    exp (-2 * (n:ℝ)) ≤ (n:ℝ)^(-kappa s) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [neg_mul]
  exact rate_of_exponent hn hs hs' ((log_le_sub_one_of_pos hp).trans (by linarith))

theorem radius_error (ha : 0 < a) (hC : 0 ≤ C) (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1) :
    windowError C a (hardRadius a n) ≤ windowFactor C a * (n:ℝ)^(-kappa s) := by
  have hr := radiusScale_pos ha
  have hp := log_particles_pos hn
  have hw : 1 ≤ a/8 * radiusScale a := by
    have hh := log_pos (by norm_num : (1:ℝ) < 2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show 8/a ≤ radiusScale a from le_add_of_nonneg_left (by positivity)) (by positivity))
    exact le_of_eq (by field_simp)
  rw [windowError,hardRadius,Real.sq_sqrt (mul_nonneg hr.le hp.le),neg_mul,
    ← mul_assoc,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (rate_of_exponent hn hs hs'
    (le_mul_of_one_le_left hp.le hw)) (window_factor_nonneg hC a)

end FengWangKac.Boltzmann
