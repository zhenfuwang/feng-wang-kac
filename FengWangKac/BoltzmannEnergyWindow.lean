import FengWangKac.BoltzmannEmpirical

/-! # Exponential moments of the kinetic energy beyond a velocity threshold -/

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

def tailEnergy (R x : ℝ) := if R^2/2 < x then x else 0
def energyWindow (R : ℝ) (v : Velocity) := tailEnergy R (‖v‖^2)
def Bmoment (R : ℝ) (V : Configuration n) := sampleMean (energyWindow R) V
def windowFactor (C a : ℝ) := ∫ v : Velocity, bell C (a/2) v
def windowError (C a R : ℝ) := exp (-(a/8) * R^2) * windowFactor C a
def windowBell (C a R : ℝ) (v : Velocity) := exp (-(a/8) * R^2) * bell C (a/2) v

theorem tailEnergy_bounds (R : ℝ) {x : ℝ} (hx : 0 ≤ x) : tailEnergy R x ∈ Icc 0 x := by
  unfold tailEnergy
  split <;> simp [hx]

theorem window_nonneg (R : ℝ) (v : Velocity) : 0 ≤ energyWindow R v :=
  (tailEnergy_bounds R (sq_nonneg _)).1

theorem measurable_window (R : ℝ) : Measurable (energyWindow R) := by
  unfold energyWindow tailEnergy
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
    measurable_const

theorem window_factor_nonneg (hC : 0 ≤ C) (a : ℝ) : 0 ≤ windowFactor C a :=
  integral_nonneg fun _ => mul_nonneg hC (exp_pos _).le

theorem windowBell_integrable (C R : ℝ) (ha : 0 < a) : Integrable (windowBell C a R) :=
  ((gaussian_integrable_velocity (half_pos ha)).const_mul C).const_mul _

theorem integral_windowBell (C a R : ℝ) :
    (∫ v, windowBell C a R v) = windowError C a R := by
  unfold windowBell windowError windowFactor
  rw [integral_const_mul]

namespace TwoGaussians

theorem window_tilt (h : TwoGaussians f c C a A) {v : Velocity}
    (hv : R^2/2 ≤ ‖v‖^2) :
    f v * exp (a/4 * ‖v‖^2) ≤ windowBell C a R v := by
  refine (mul_le_mul_of_nonneg_right (h.upper v) (exp_pos _).le).trans ?_
  rw [windowBell,bell,bell,mul_assoc,← exp_add,mul_left_comm _ C,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hv h.decay.le])) h.upper_pos.le

theorem window_upper (h : TwoGaussians f c C a A) (R : ℝ) (v : Velocity) :
    expWeight f (energyWindow R) (a/4) v ≤ f v + windowBell C a R v := by
  rw [expWeight,energyWindow,tailEnergy]
  split
  · next hv => exact (h.window_tilt hv.le).trans (le_add_of_nonneg_left (h.pos v).le)
  rw [mul_zero,exp_zero,mul_one]
  exact le_add_of_nonneg_right
    (mul_nonneg (exp_pos _).le (mul_nonneg h.upper_pos.le (exp_pos _).le))

theorem window_partition (h : TwoGaussians f c C a A) (hf : PositiveDensity f) (R : ℝ) :
    Integrable (expWeight f (energyWindow R) (a/4)) ∧
    log (∫ v, expWeight f (energyWindow R) (a/4) v) ≤ windowError C a R := by
  have hi := hf.integrable.add'' (windowBell_integrable C R h.decay)
  have hm : AEStronglyMeasurable (expWeight f (energyWindow R) (a/4)) volume :=
    (hf.integrable.aemeasurable.mul
      (measurable_const.mul (measurable_window R)).exp.aemeasurable).aestronglyMeasurable
  have hp (v : Velocity) : f v ≤ expWeight f (energyWindow R) (a/4) v :=
    le_mul_of_one_le_right (hf.pos _).le (one_le_exp_iff.mpr
      (mul_nonneg (div_nonneg h.decay.le (by norm_num)) (window_nonneg R v)))
  have he : Integrable (expWeight f (energyWindow R) (a/4)) := by
    refine hi.mono' hm ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg ((hf.pos _).le.trans (hp v))]
    exact h.window_upper R v
  have hl := integral_mono hf.integrable he hp
  have hu := integral_mono he hi (h.window_upper R)
  rw [hf.mass] at hl
  rw [integral_add hf.integrable (windowBell_integrable C R h.decay),hf.mass,
    integral_windowBell] at hu
  exact ⟨he,(Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hl)).trans (by linarith)⟩

end TwoGaussians
end FengWangKac.Boltzmann
