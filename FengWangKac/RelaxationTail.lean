import FengWangKac.LargeNumbersGaussian
import FengWangKac.MaxwellianEntropy

/-!
# Gaussian tails in the relaxation argument of Lemma 6.2

The velocity cutoff is expressed using the Japanese bracket. Half of the
exponential energy moment absorbs the quadratic weight. The other half controls
the radius dependence, including for radii below one.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {l L c M R C : ℝ} {f : Velocity → ℝ}

/-- The tail set in the entropy production inequality of Section 6. -/
def relaxationTail (R : ℝ) := {v : Velocity | R ≤ bracket v}

theorem measurableSet_relaxationTail (R : ℝ) : MeasurableSet (relaxationTail R) := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  exact measurableSet_le measurable_const hb.measurable

/-- Weighted Gaussian tail bound from one exponential energy moment. -/
theorem ExponentialEnergy.tail_energy (h : ExponentialEnergy f c M) (hR : 0 < R) :
    (∫ v in relaxationTail R, bracket v ^ 2 * f v) ≤
      M / (c / 2) * exp (-(c / 2) * R ^ 2) := by
  let b := exp (-(c / 2) * R ^ 2) / (c / 2)
  have hc := h.rate_pos
  have hb : 0 < b := by unfold b; positivity
  have hi := h.integrable.const_mul b
  have hp : ∀ᵐ v ∂volume, 0 ≤ b * tiltedDensity c f v :=
    h.nonneg.mono fun _ hv => mul_nonneg hb.le (mul_nonneg (exp_pos _).le hv)
  calc
    _ ≤ ∫ v in relaxationTail R, b * tiltedDensity c f v := by
      refine integral_mono_ae h.second_moment.1.integrableOn hi.integrableOn ?_
      filter_upwards [ae_restrict_of_ae h.nonneg, ae_restrict_mem (measurableSet_relaxationTail R)]
        with v hv ht
      have hsq : R ^ 2 ≤ bracket v ^ 2 := pow_le_pow_left₀ hR.le ht _
      rw [tiltedDensity, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hv
      unfold b
      rw [div_mul_eq_mul_div, ← exp_add, le_div_iff₀ (half_pos hc)]
      have he := exp_le_exp.mpr (show c / 2 * bracket v ^ 2 ≤
          -(c / 2) * R ^ 2 + c * bracket v ^ 2 by
        linarith only [mul_le_mul_of_nonneg_left hsq hc.le])
      linarith only [he, add_one_le_exp (c / 2 * bracket v ^ 2)]
    _ ≤ ∫ v, b * tiltedDensity c f v := setIntegral_le_integral hi hp
    _ ≤ b * M := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.bound hb.le
    _ = _ := by unfold b; ring

theorem ExponentialEnergy.tail_mass (h : ExponentialEnergy f c M) (hR : 0 < R) :
    (∫ v in relaxationTail R, f v) ≤ M / (c / 2) * exp (-(c / 2) * R ^ 2) := by
  refine le_trans (integral_mono_ae h.density_integrable.integrableOn
    h.second_moment.1.integrableOn ?_) (h.tail_energy hR)
  filter_upwards [ae_restrict_of_ae h.nonneg] with v hv
  exact le_mul_of_one_le_left hv (by rw [bracket_sq]; simp)

/-- Coefficient of the quadratic bound on the absolute logarithm. -/
def logProfileBound (l L : ℝ) := |log l| + |log L| + L

theorem logProfileBound_pos (l : ℝ) (hL : 0 < L) : 0 < logProfileBound l L := by
  unfold logProfileBound
  positivity

theorem GaussianProfile.abs_log_le (h : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L) :
    ∀ᵐ v ∂volume, |log (f v)| ≤ logProfileBound l L * bracket v ^ 2 := by
  filter_upwards [h.lower, h.upper] with v hv hu
  have hlo := log_le_log (mul_pos hl (exp_pos _)) hv
  have hup := log_le_log (h.pos v) hu
  rw [log_mul hl.ne' (exp_pos _).ne', log_exp] at hlo
  rw [log_mul hL.ne' (exp_pos _).ne', log_exp] at hup
  have ht := mul_nonneg (add_nonneg (abs_nonneg (log l)) (abs_nonneg (log L))) (sq_nonneg ‖v‖)
  rw [logProfileBound, bracket_sq, abs_le]
  constructor
  · linarith only [hlo, neg_le_abs (log l), abs_nonneg (log L), ht, hL]
  · linarith only [hup, le_abs_self (log L), abs_nonneg (log l), ht, hL,
      mul_nonneg hl.le (sq_nonneg ‖v‖), mul_nonneg hL.le (sq_nonneg ‖v‖)]

/-- Absolute control of the entropy tail, including its negative part. -/
theorem GaussianProfile.tail_entropy (h : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L)
    (e : ExponentialEnergy f c M) (hR : 0 < R) :
    Integrable (fun v => f v * log (f v)) ∧
    |∫ v in relaxationTail R, f v * log (f v)| ≤
      logProfileBound l L * (M / (c / 2) * exp (-(c / 2) * R ^ 2)) := by
  have hdom : ∀ᵐ v ∂volume, |f v * log (f v)| ≤ logProfileBound l L * (bracket v ^ 2 * f v) := by
    filter_upwards [h.abs_log_le hl hL] with v hv
    rw [abs_mul, abs_of_pos (h.pos v), mul_comm (f v), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv (h.pos v).le
  have hi := e.second_moment.1.const_mul (logProfileBound l L)
  have im := h.integrable.aemeasurable
  have it : Integrable (fun v => f v * log (f v)) :=
    hi.mono' (im.mul im.log).aestronglyMeasurable hdom
  refine ⟨it, abs_integral_le_integral_abs.trans ((integral_mono_ae it.abs.integrableOn
    hi.integrableOn (ae_restrict_of_ae hdom)).trans ?_)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (e.tail_energy hR) (logProfileBound_pos l hL).le

/-- The three terms subtracted from H in the cited lower bound. -/
def relaxationError (C : ℝ) (f : Velocity → ℝ) (R : ℝ) :=
  (∫ v in relaxationTail R, f v * log (f v)) +
    C * (∫ v in relaxationTail R, bracket v ^ 2 * f v) +
    C * (∫ v in relaxationTail R, maxwellian v)

/-- Uniform tail estimate in Lemma 6.2 for all densities of the specified
Gaussian class. The Maxwellian is put in the same enlarged class. -/
theorem relaxationError_bound (hl : 0 < l) (hL : 0 < L) (hC : 0 ≤ C) :
    ∃ A > (0 : ℝ), ∃ d > (0 : ℝ), ∀ f, GaussianProfile l L f →
      ∀ R : ℝ, 0 < R → relaxationError C f R ≤ A * exp (-d * R ^ 2) := by
  obtain ⟨l', hl', L', hL', hM, hcommon⟩ := common_maxwellian_bounds hl hL
  have eM := hM.exponentialEnergy hl' hL'
  let d := 2 * energyTilt (max L' l'⁻¹) / 2
  let B := gaussianMomentBound (max L' l'⁻¹) / d
  have hd : 0 < d := half_pos eM.rate_pos
  have hB : 0 < B := div_pos eM.bound_pos hd
  have hp := logProfileBound_pos l hL
  refine ⟨(logProfileBound l L + C + C) * B, by positivity, d, hd, ?_⟩
  intro f hf R hR
  have e := (hcommon f hf).exponentialEnergy hl' hL'
  have he := (le_abs_self _).trans (hf.tail_entropy hl hL e hR).2
  have hw := mul_le_mul_of_nonneg_left (e.tail_energy hR) hC
  have hm := mul_le_mul_of_nonneg_left (eM.tail_mass hR) hC
  refine (add_le_add (add_le_add he hw) hm).trans_eq ?_
  unfold B d
  ring

end FengWangKac
