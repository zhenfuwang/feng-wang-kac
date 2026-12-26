import FengWangKac.SharpPowerDynamics
import FengWangKac.KacEntropyYoungAlgebra

/-!
# Spatial terms of the power chain rule

U denotes the logarithmic score of the reference, A the relative
score, and w the time derivative of the log reference. The pointwise
defect separates the reference contribution from the collision loss.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L B p : ℝ}
  {A U : Configuration N → Configuration N} {w : Configuration N → ℝ}

def powerDefect (A U : Configuration N → Configuration N)
    (w : Configuration N → ℝ) (p : ℝ) (V : Configuration N) :=
  -(KacEntropyYoung.mixed V (p • A V) (U V) + w V)

def tiltDefect (P G : Configuration N → ℝ) (A U : Configuration N → Configuration N)
    (w : Configuration N → ℝ) (B p : ℝ) :=
  ∫ V, powerDefect A U w p V * truncatedTilt P G B p V

def powerRateDensity (P G : Configuration N → ℝ) (A U : Configuration N → Configuration N)
    (w : Configuration N → ℝ) (p v : ℝ) (V : Configuration N) :=
  powerRate p v (log (P V / G V)) (collisionForm V (p • A V)) (powerDefect A U w p V) *
    powerDensity P G p V

theorem tilt_integral (P G : Configuration N → ℝ) (B p : ℝ)
    (X : Configuration N → ℝ) :
    (∫ V, X V * truncatedTilt P G B p V) =
      (truncatedPower P G B p)⁻¹ * ∫ V in lowEnergy B N, X V * powerDensity P G p V := by
  simp only [truncatedTilt,← indicator_mul_right _ X,← mul_div_assoc]
  rw [integral_indicator measurableSet_lowEnergy,integral_div,div_eq_inv_mul]

theorem tilt_integrable_of_local (P G : Configuration N → ℝ) (B p : ℝ)
    {X : Configuration N → ℝ}
    (hi : IntegrableOn (fun V => X V * powerDensity P G p V) (lowEnergy B N)) :
    Integrable (fun V => X V * truncatedTilt P G B p V) := by
  simp only [truncatedTilt,← indicator_mul_right _ X,← mul_div_assoc]
  rw [integrable_indicator_iff measurableSet_lowEnergy]
  exact hi.div_const _

theorem PowerEnvelope.tilt_power_rate (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hz : 0 < truncatedPower P G B p)
    (hj : Integrable (tiltCostDensity P G A B p))
    (hi : Integrable (fun V => powerDefect A U w p V * truncatedTilt P G B p V)) (v : ℝ) :
    (truncatedPower P G B p)⁻¹ * (∫ V in lowEnergy B N, powerRateDensity P G A U w p v V) =
      powerRate p v (tiltSlope P G B p) (tiltCost P G A B p) (tiltDefect P G A U w B p) := by
  let X := fun V => powerRate p v (log (P V / G V))
    (collisionForm V (p • A V)) (powerDefect A U w p V)
  refine (tilt_integral P G B p X).symm.trans ?_
  have he (V) : X V * truncatedTilt P G B p V =
      (p - 1) * (-p⁻¹ * tiltCostDensity P G A B p V +
        powerDefect A U w p V * truncatedTilt P G B p V) +
          v * (log (P V / G V) * truncatedTilt P G B p V) := by
    unfold X powerRate tiltCostDensity
    ring
  have h₁ := hj.const_mul (-p⁻¹)
  have h₂ := (hP.tilt_log_integrable hG hl hL hz).const_mul v
  simp_rw [he]
  have h₃ : Integrable (fun V => -p⁻¹ * tiltCostDensity P G A B p V +
      powerDefect A U w p V * truncatedTilt P G B p V) := h₁.add hi
  rw [integral_add (h₃.const_mul (p - 1)) h₂,integral_const_mul,
    integral_add h₁ hi, integral_const_mul,integral_const_mul]
  rfl

end FengWangKac.Sharp
