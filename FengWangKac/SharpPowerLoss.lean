import FengWangKac.IMSAlgebra
import FengWangKac.SharpPowerTilt

/-!
# Power dissipation and the cost of the tilt

The score argument A is the logarithmic gradient of the ratio. The factor one quarter comes
from taking the half-power before applying the collision form.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L B p : ℝ}
  {A : Configuration N → Configuration N}

def powerLossDensity (P G : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (p : ℝ) (V : Configuration N) :=
  collisionForm V (p • A V) * powerDensity P G p V / 4

def tiltCostDensity (P G : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (B p : ℝ) (V : Configuration N) :=
  collisionForm V (p • A V) * truncatedTilt P G B p V

def tiltCost (P G : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (B p : ℝ) := ∫ V, tiltCostDensity P G A B p V

theorem powerLossDensity_eq {V : Configuration N} (hv : 0 < P V) (hw : 0 < G V) :
    powerLossDensity P G A p V =
      G V * collisionForm V (((P V / G V) ^ (p / 2) / 2) • p • A V) := by
  have hx : ((P V / G V) ^ (p / 2)) ^ 2 = (P V / G V) ^ p := by
    rw [sq,← rpow_add (div_pos hv hw),add_halves]
  rw [powerLossDensity,powerDensity,ims_collisionForm_smul V (p • A V),div_pow,hx]
  ring

theorem PowerEnvelope.powerLoss_nonneg (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (A : Configuration N → Configuration N) (p : ℝ) :
    0 ≤ᵐ[volume] powerLossDensity P G A p :=
  (hP.power_pos hG p).mono fun _ h =>
    div_nonneg (mul_nonneg (collisionForm_nonneg _ _) h.le) (by norm_num)

theorem PowerEnvelope.tiltCost_nonneg (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hz : 0 < truncatedPower P G B p) (A : Configuration N → Configuration N) :
    0 ≤ tiltCost P G A B p := by
  apply integral_nonneg_of_ae
  filter_upwards [hP.tilt_nonneg hG hz] with V hv
  exact mul_nonneg (collisionForm_nonneg _ _) hv

theorem restore_power_density (hz : 0 < truncatedPower P G B p)
    (A : Configuration N → Configuration N) :
    (lowEnergy B N).indicator (powerLossDensity P G A p) =
      fun V => truncatedPower P G B p * (tiltCostDensity P G A B p V / 4) := by
  funext V
  by_cases hv : V ∈ lowEnergy B N
  · rw [indicator_of_mem hv, powerLossDensity, tiltCostDensity, truncatedTilt,
      indicator_of_mem hv]
    field_simp
  simp [hv,tiltCostDensity,truncatedTilt]

theorem power_loss_integrableOn (hz : 0 < truncatedPower P G B p)
    (hi : Integrable (tiltCostDensity P G A B p)) :
    IntegrableOn (powerLossDensity P G A p) (lowEnergy B N) := by
  rw [← integrable_indicator_iff measurableSet_lowEnergy,restore_power_density hz]
  exact (hi.div_const _).const_mul _

theorem power_loss_eq (hz : 0 < truncatedPower P G B p)
    (A : Configuration N → Configuration N) :
    (∫ V in lowEnergy B N, powerLossDensity P G A p V) =
      exp (log (truncatedPower P G B p)) * (tiltCost P G A B p / 4) := by
  rw [← integral_indicator measurableSet_lowEnergy,restore_power_density hz,
    integral_const_mul, integral_div, exp_log hz, tiltCost]

end FengWangKac.Sharp
