import FengWangKac.SharpTailBounds
import FengWangKac.SharpTailIMS

/-!
# Quantitative bounds for the mass retained by the smooth cutoff

After multiplication by the normalizing power, the retained mass is
at least 1/4. This lower bound allows the logarithmic cutoff score
to be used without requiring a strictly positive cutoff everywhere.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L K B p : ℝ}

theorem PowerEnvelope.tiltMass_le (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hz : 0 < truncatedPower P G B p) (K : ℝ) : tiltMass P G K B p ≤ 1 := by
  refine (integral_mono_ae ?_ (tilt_integrable hz) ?_).trans_eq (tilt_mass hz)
  · refine (tilt_integrable hz).bdd_mul' ((tiltRoot_smooth K).continuous.pow 2).aestronglyMeasurable
      (c := 1) ?_
    filter_upwards with V
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (tiltRoot_range K V).2
  filter_upwards [hP.tilt_nonneg hG hz] with V hv
  exact mul_le_of_le_one_left hv (tiltRoot_range K V).2

theorem PowerEnvelope.tiltMass_lower (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hp : 1 ≤ p) (hq : p ≤ powerMax l L)
    (hK : powerThreshold l L ≤ K) (hB : K ≤ B) :
    1 / 4 ≤ truncatedPower P G B p * tiltMass P G K B p := by
  have hK' := (powerThreshold_pos hl L).trans_le hK
  have hz := (power_tail_bounds hl hL hP hG hn hp hq hK hB).pos
  have hm := (power_tail_bounds hl hL hP hG hn hp hq hK le_rfl).quarter
  have hi : Integrable (fun V => tiltRoot K V ^ 2 * truncatedTilt P G B p V) := by
    refine (tilt_integrable hz).bdd_mul' ((tiltRoot_smooth K).continuous.pow 2).aestronglyMeasurable
      (c := 1) ?_
    filter_upwards with V
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (tiltRoot_range K V).2
  refine hm.trans ?_
  rw [truncatedPower,← integral_indicator measurableSet_lowEnergy,tiltMass,imsMass,
    ← integral_const_mul]
  refine integral_mono_ae ((hP.power_integrable hG hl hL hn hp hq).indicator measurableSet_lowEnergy)
    (hi.const_mul _) ?_
  filter_upwards [hP.tilt_nonneg hG hz] with V hv
  by_cases hV : V ∈ lowEnergy K N
  · have hV' : V ∈ lowEnergy B N := le_trans hV (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))
    rw [Set.indicator_of_mem hV,tiltRoot_one hK' hn hV,one_pow,one_mul,
      truncatedTilt,Set.indicator_of_mem hV',mul_div_cancel₀ _ hz.ne']
  rw [Set.indicator_of_notMem hV]
  exact mul_nonneg hz.le (mul_nonneg (sq_nonneg _) hv)

theorem PowerEnvelope.tiltMass_pos (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hp : 1 ≤ p) (hq : p ≤ powerMax l L)
    (hK : powerThreshold l L ≤ K) (hB : K ≤ B) :
    0 < tiltMass P G K B p := by
  have hz := (power_tail_bounds hl hL hP hG hn hp hq hK hB).pos
  have h := hP.tiltMass_lower hG hl hL hn hp hq hK hB
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h) hz.le

end FengWangKac.Sharp
