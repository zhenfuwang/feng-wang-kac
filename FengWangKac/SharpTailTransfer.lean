import FengWangKac.SharpTailRelative
import FengWangKac.SharpTailDomination
import FengWangKac.SharpPowerLoss
import FengWangKac.DefectRelative

/-!
# Localizing the collision cost of the tilt

The radial derivative cancels exactly in the collision form. This
allows the cost on the smooth branch to be recovered by multiplying
the unlocalized cost by the square of the cutoff.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L K B p : ℝ}
  {A : Configuration N → Configuration N} {f : Velocity → ℝ} {U H : ℝ}

theorem PowerEnvelope.tiltCost_integrable (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L G) (hl : 0 < l) (hL : 0 < L) (hn : 0 < N)
    (ha : HasWeakScore P A) (hd : Integrable (dissipationDensity P A))
    (hf : FluxBounds f U H) (hz : 0 < truncatedPower P G B p) :
    Integrable (tiltCostDensity P G (shiftScore f A) B p) := by
  have hn' : (N : ℝ) ≠ 0 := by positivity
  have h := hP.tilt_shifted_dissipation hG hl hL hn ha hd hf hz
  simpa only [tiltCostDensity,dissipationDensity,Pi.smul_apply,div_mul_cancel₀ _ hn']
    using h.mul_const (N : ℝ)

theorem cutoffTilt_dissipation (f : Velocity → ℝ) {K : ℝ}
    (hi : Integrable (tiltCostDensity P G (shiftScore f A) B p)) :
    Integrable (dissipationDensity (cutoffTilt P G K B p) (cutoffScore f A K p)) := by
  unfold dissipationDensity
  simp only [cutoffScore_collision]
  exact (ims_weighted_integrable (U := fun V => collisionForm V (p • shiftScore f A V))
    hi K).div_const _

theorem cutoffTilt_cost_eq (hn : 0 < N) (f : Velocity → ℝ)
    (A : Configuration N → Configuration N) (hm : 0 < tiltMass P G K B p) :
    tiltMass P G K B p * (N * dissipation (cutoffTilt P G K B p) (cutoffScore f A K p)) =
      ∫ V, tiltRoot K V ^ 2 * tiltCostDensity P G (shiftScore f A) B p V := by
  have hn' : (N:ℝ) ≠ 0 := by positivity
  rw [dissipation,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with V
  rw [dissipationDensity,cutoffScore_collision,tiltCostDensity,mul_div_cancel₀ _ hn']
  change tiltMass P G K B p * (collisionForm V (p • shiftScore f A V) *
    (tiltRoot K V ^ 2 * truncatedTilt P G B p V / tiltMass P G K B p)) = _
  field_simp

end FengWangKac.Sharp
