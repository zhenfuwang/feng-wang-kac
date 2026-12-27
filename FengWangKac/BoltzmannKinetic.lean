import FengWangKac.BoltzmannAngularMajorant
import FengWangKac.BoltzmannGaussian

/-! # Integrability of the kinetic factor near zero and in the Gaussian tail -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}

open Metric

theorem kinetic_small (hγ : -3 ≤ γ) {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) :
    kinetic γ r ≤ 2 * (r^2)⁻¹ := by
  rcases hr.eq_or_lt with hr|hr
  · subst r
    simp [kinetic]
  have hh : r ^ γ ≤ (r ^ 3)⁻¹ := by
    have he := rpow_le_rpow_of_exponent_ge hr hs hγ
    rw [rpow_neg hr.le,show (3 : ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast] at he
    exact he
  have hu : r + r^2 ≤ 2*r := by nlinarith
  exact (mul_le_mul hh hu (by positivity) (by positivity)).trans_eq (by field_simp)

theorem kinetic_large (hγ : γ ≤ 0) {r : ℝ} (hr : 1 ≤ r) : kinetic γ r ≤ 2*r^2 := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  exact (mul_le_of_le_one_left (show 0 ≤ r + r^2 by positivity)
    (rpow_le_one_of_one_le_of_nonpos hr hγ)).trans (by nlinarith)

theorem gaussian_tail (ha : 0 < a) (r : ℝ) :
    2 * r^2 * exp (-a*r^2) ≤ 4/a * exp (-(a/2)*r^2) := by
  have he : 2*r^2 ≤ 4/a * exp (a/2*r^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [add_one_le_exp (a/2*r^2)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  congr 2
  ring

theorem kinetic_gaussian (hl : -3 ≤ γ) (hγ : γ ≤ 0) (ha : 0 < a) :
    Integrable (fun z : Velocity => kinetic γ ‖z‖ * exp (-a * ‖z‖^2)) := by
  have hi : Integrable fluxSingularity := integrable_inverse_square_ball 1
  refine ((hi.const_mul 2).add'' ((gaussian_integrable_velocity (half_pos ha)).const_mul
    (4/a))).mono' ?_ ?_
  · unfold kinetic
    exact (by fun_prop : Measurable (fun z : Velocity =>
      ‖z‖ ^ γ * (‖z‖ + ‖z‖^2) * exp (-a * ‖z‖^2))).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (kinetic_nonneg _ (norm_nonneg _)) (exp_pos _).le)]
  by_cases hs : ‖z‖ ≤ 1
  · have hv : z ∈ closedBall (0 : Velocity) 1 := by simpa using hs
    have he : exp (-a * ‖z‖^2) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
    refine (mul_le_of_le_one_right (kinetic_nonneg _ (norm_nonneg _)) he).trans
      ((kinetic_small hl (norm_nonneg _) hs).trans ?_)
    simp only [fluxSingularity,indicator_of_mem hv]
    exact le_add_of_nonneg_right (by positivity)
  have hv : z ∉ closedBall (0 : Velocity) 1 := by simpa using hs
  simp only [fluxSingularity,indicator_of_notMem hv,mul_zero,zero_add]
  exact (mul_le_mul_of_nonneg_right (kinetic_large hγ (le_of_not_ge hs))
    (exp_pos _).le).trans (gaussian_tail ha _)

end FengWangKac.Boltzmann
