import FengWangKac.BoltzmannSectorMoments

/-! # Exponentially small reference moments above the velocity threshold -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {g : Velocity → ℝ}

theorem windowError_nonneg (hC : 0 ≤ C) (a R : ℝ) : 0 ≤ windowError C a R :=
  mul_nonneg (exp_pos _).le (window_factor_nonneg hC a)

theorem linear_tilt (ha : 0 < a) (x : ℝ) :
    x ≤ (4/a) * exp (a/4*x) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [Real.add_one_le_exp (a/4*x)]

theorem square_tilt (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    x^2 ≤ (8/a)^2 * exp (a/4*x) := by
  have h := pow_le_pow_left₀ hx (linear_tilt (half_pos ha) x) 2
  rw [mul_pow,← Real.exp_nat_mul] at h
  rw [show 4/(a/2) = 8/a by ring,
    show (↑(2:ℕ) : ℝ) * (a/2/4*x) = a/4*x by push_cast; ring] at h
  exact h

namespace TwoGaussians

theorem tail_moment (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hg : Measurable g) (hp : ∀ v, 0 ≤ g v) (hm : 0 ≤ M)
    (hz : ∀ v, ‖v‖^2 ≤ R^2/2 → g v = 0)
    (hb : ∀ v, g v ≤ M * exp (a/4*‖v‖^2)) :
    Integrable (fun v => f v * g v) ∧ (∫ v, f v * g v) ≤ M * windowError C a R := by
  have hi := (windowBell_integrable C R h.decay).const_mul M
  have he (v : Velocity) : f v * g v ≤ M * windowBell C a R v := by
    rcases le_or_gt (‖v‖^2) (R^2/2) with hv|hv
    · rw [hz _ hv,mul_zero]
      exact mul_nonneg hm (mul_nonneg (exp_pos _).le (mul_nonneg h.upper_pos.le (exp_pos _).le))
    refine (mul_le_mul_of_nonneg_left (hb v) (hf.pos v).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.window_tilt hv.le) hm
  have hj : Integrable (fun v => f v * g v) := by
    refine hi.mono' (hf.integrable.1.mul hg.aestronglyMeasurable) ?_
    exact ae_of_all _ fun v => (Real.norm_of_nonneg
      (mul_nonneg (hf.pos v).le (hp v))).le.trans (he v)
  refine ⟨hj,(integral_mono hj hi he).trans_eq ?_⟩
  rw [integral_const_mul,integral_windowBell]

theorem window_moment (h : TwoGaussians f c C a A) (hf : PositiveDensity f) (R : ℝ) :
    Integrable (fun v => f v * energyWindow R v) ∧
    (∫ v, f v * energyWindow R v) ≤ (4/a) * windowError C a R :=
  h.tail_moment hf (measurable_window R) (window_nonneg R)
    (div_nonneg (by norm_num) h.decay.le) (fun _ hv => if_neg (not_lt.mpr hv))
    (fun _ => (tailEnergy_bounds R (sq_nonneg _)).2.trans (linear_tilt h.decay _))

theorem psi_moment (h : TwoGaussians f c C a A) (hf : PositiveDensity f) (hR : 1 ≤ R) :
    Integrable (fun v => f v * psi R (‖v‖^2)) ∧
    (∫ v, f v * psi R (‖v‖^2)) ≤ (8/a)^2 * windowError C a R :=
  h.tail_moment hf
    ((measurable_psi R).comp (by fun_prop : Measurable (fun v : Velocity => ‖v‖^2)))
    (fun _ => psi_nonneg R (sq_nonneg _)) (sq_nonneg _)
    (fun v hv => psi_zero (by linarith) (sq_nonneg _) (by linarith [sq_nonneg R]))
    (fun _ => (psi_upper hR (sq_nonneg _)).trans (square_tilt h.decay (sq_nonneg _)))

end TwoGaussians
end FengWangKac.Boltzmann
