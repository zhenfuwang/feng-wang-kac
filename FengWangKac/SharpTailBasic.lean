import FengWangKac.EnergyTail
import FengWangKac.LargeNumbers
import FengWangKac.RenyiGaussian

/-!
# Truncated power moments

Notation for Section 4 of the sharp Landau estimates. The Gaussian
envelope is written in logarithmic units. The energy includes the
constant term N, so a negative constant per particle can be absorbed
into the decay exponent of the lower bound.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L p B : ℝ}

def powerDensity (P G : Configuration N → ℝ) (p : ℝ) (V : Configuration N) :=
  G V * (P V / G V) ^ p

def truncatedPower (P G : Configuration N → ℝ) (B p : ℝ) :=
  ∫ V in lowEnergy B N, powerDensity P G p V

structure PowerEnvelope (l L : ℝ) (P : Configuration N → ℝ) : Prop where
  mass : (∫ V, P V) = 1
  bounds : ∀ᵐ V ∂volume, exp (-L * energy V) ≤ P V ∧ P V ≤ exp (L * N - l * energy V)

namespace PowerEnvelope

theorem integrable (h : PowerEnvelope l L P) : Integrable P :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem pos (h : PowerEnvelope l L P) : ∀ᵐ V ∂volume, 0 < P V :=
  h.bounds.mono fun _ hv => (exp_pos _).trans_le hv.1

theorem nonneg (h : PowerEnvelope l L P) : ∀ᵐ V ∂volume, 0 ≤ P V :=
  h.pos.mono fun _ hv => hv.le

theorem power_measurable (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G) (p : ℝ) :
    AEStronglyMeasurable (powerDensity P G p) volume :=
  (hG.integrable.aemeasurable.mul
    ((hP.integrable.aemeasurable.div hG.integrable.aemeasurable).pow_const p)).aestronglyMeasurable

theorem power_pos (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G) (p : ℝ) :
    ∀ᵐ V ∂volume, 0 < powerDensity P G p V := by
  filter_upwards [hP.pos,hG.pos] with V hp hg
  exact mul_pos hg (rpow_pos_of_pos (div_pos hp hg) p)

theorem power_one (hG : PowerEnvelope l L G) (P : Configuration N → ℝ) :
    powerDensity P G 1 =ᵐ[volume] P := by
  filter_upwards [hG.pos] with V hg
  rw [powerDensity,rpow_one,mul_div_cancel₀ _ hg.ne']

theorem truncatedPower_one (hG : PowerEnvelope l L G) (P : Configuration N → ℝ) (B : ℝ) :
    truncatedPower P G B 1 = ∫ V in lowEnergy B N, P V :=
  integral_congr_ae (ae_restrict_of_ae (hG.power_one P))

theorem truncatedPower_one_le (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G) (B : ℝ) :
    truncatedPower P G B 1 ≤ 1 := by
  rw [hG.truncatedPower_one]
  exact (setIntegral_le_integral hP.integrable hP.nonneg).trans_eq hP.mass

theorem power_self (h : PowerEnvelope l L G) (p : ℝ) :
    powerDensity G G p =ᵐ[volume] G := by
  filter_upwards [h.pos] with V hg
  rw [powerDensity,div_self hg.ne',one_rpow,mul_one]

theorem truncatedPower_self_le (h : PowerEnvelope l L G) (B p : ℝ) :
    truncatedPower G G B p ≤ 1 := by
  rw [truncatedPower,integral_congr_ae (ae_restrict_of_ae (h.power_self p))]
  exact (setIntegral_le_integral h.integrable h.nonneg).trans_eq h.mass

end PowerEnvelope
end FengWangKac.Sharp
