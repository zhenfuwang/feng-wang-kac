import FengWangKac.SharpTailPower

/-!
# The normalized power tilt and its entropy

All logarithms in the entropy formula occur on the support of the
truncated density. Its finite energy support and the Gaussian bounds
make the log likelihood ratio integrable against the tilted law.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L B p : ℝ}

def truncatedTilt (P G : Configuration N → ℝ) (B p : ℝ) :=
  (lowEnergy B N).indicator (fun V => powerDensity P G p V / truncatedPower P G B p)

theorem tilt_support (P G : Configuration N → ℝ) (B p : ℝ) :
    Function.support (truncatedTilt P G B p) ⊆ lowEnergy B N :=
  Set.support_indicator_subset

theorem tilt_mass (hz : 0 < truncatedPower P G B p) :
    (∫ V, truncatedTilt P G B p V) = 1 := by
  rw [truncatedTilt,integral_indicator measurableSet_lowEnergy,integral_div]
  exact div_self hz.ne'

theorem tilt_integrable (hz : 0 < truncatedPower P G B p) :
    Integrable (truncatedTilt P G B p) :=
  Integrable.of_integral_ne_zero ((tilt_mass hz).trans_ne one_ne_zero)

namespace PowerEnvelope

theorem tilt_nonneg (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hz : 0 < truncatedPower P G B p) : ∀ᵐ V ∂volume, 0 ≤ truncatedTilt P G B p V := by
  filter_upwards [hP.power_pos hG p] with V hv
  by_cases hs : V ∈ lowEnergy B N
  · rw [truncatedTilt,Set.indicator_of_mem hs]
    exact (div_pos hv hz).le
  simp [truncatedTilt,hs]

theorem tilt_log_integrable (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hz : 0 < truncatedPower P G B p) :
    Integrable (fun V => log (P V / G V) * truncatedTilt P G B p V) := by
  have hi := tilt_integrable hz
  refine (hi.norm.const_mul (2 * L * (B * N))).mono'
    ((hP.integrable.aemeasurable.div hG.integrable.aemeasurable).log.aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
  filter_upwards [hP.ratio_bounds hG hl hL] with V hv
  rw [norm_mul]
  by_cases ht : truncatedTilt P G B p V = 0
  · simp [ht]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact hv.trans (mul_le_mul_of_nonneg_left (tilt_support P G B p ht) (by positivity))

theorem tilt_entropy_density (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hz : 0 < truncatedPower P G B p) :
    entropyDensity (truncatedTilt P G B p) G =ᵐ[volume]
      fun V => (p * log (P V / G V) - log (truncatedPower P G B p)) * truncatedTilt P G B p V := by
  filter_upwards [hP.pos,hG.pos] with V hv hw
  by_cases ht : V ∈ lowEnergy B N
  · have hpos := div_pos hv hw
    have he : powerDensity P G p V / truncatedPower P G B p / G V =
        (P V / G V)^p / truncatedPower P G B p := by
      rw [powerDensity]
      field_simp
    rw [entropyDensity,truncatedTilt,Set.indicator_of_mem ht,he,
      Real.log_div (Real.rpow_pos_of_pos hpos p).ne' hz.ne',Real.log_rpow hpos,mul_comm]
  simp [entropyDensity,truncatedTilt,ht]

theorem tilt_entropyPair (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hz : 0 < truncatedPower P G B p) :
    EntropyPair (truncatedTilt P G B p) G := by
  refine ⟨hP.tilt_nonneg hG hz,hG.pos,tilt_mass hz,hG.mass,?_⟩
  rw [integrable_congr (hP.tilt_entropy_density hG hz)]
  simp only [sub_mul,mul_assoc]
  exact ((hP.tilt_log_integrable hG hl hL hz).const_mul _).sub'
    ((tilt_integrable hz).const_mul _)

end PowerEnvelope
end FengWangKac.Sharp
