import FengWangKac.SharpTailIMS
import FengWangKac.DissipationReferenceLimit

/-!
# Transferring integrability to the truncated and localized tilts

On a fixed sublevel the density ratio is bounded. The bound may depend
on the radius and on N because it is used only to justify integrability.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L K B p : ℝ} {A : Configuration N → Configuration N}
  {f : Velocity → ℝ}

theorem PowerEnvelope.tilt_weighted_integrable
    (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) {g : Configuration N → ℝ} (hi : Integrable (fun V => g V * P V))
    (B p : ℝ) : Integrable (fun V => g V * truncatedTilt P G B p V) := by
  let t := fun V => exp ((p - 1) * log (P V / G V))
  have ht : AEMeasurable t volume :=
    (aemeasurable_const.mul (hP.integrable.aemeasurable.div hG.integrable.aemeasurable).log).exp
  have h : Integrable (fun V => (lowEnergy B N).indicator t V * (g V * P V)) := by
    refine hi.bdd_mul' (ht.indicator measurableSet_lowEnergy).aestronglyMeasurable
      (c := exp (|p-1| * (2 * L * (B * N)))) ?_
    filter_upwards [hP.ratio_bounds hG hl hL] with V hv
    by_cases hV : V ∈ lowEnergy B N
    · rw [Set.indicator_of_mem hV,Real.norm_of_nonneg (exp_pos _).le]
      apply exp_le_exp.mpr
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv.trans
        (mul_le_mul_of_nonneg_left hV (by positivity))) (abs_nonneg _)
    rw [Set.indicator_of_notMem hV,norm_zero]
    exact (exp_pos _).le
  refine (h.div_const (truncatedPower P G B p)).congr ?_
  filter_upwards [hP.pos,hG.pos] with V hv hw
  by_cases hV : V ∈ lowEnergy B N
  · rw [Set.indicator_of_mem hV,truncatedTilt,Set.indicator_of_mem hV,powerDensity_eq_exp hv hw]
    have he : t V * P V = exp (p * log (P V) - (p - 1) * log (G V)) := by
      unfold t
      rw [log_div hv.ne' hw.ne',show p * log (P V) - (p - 1) * log (G V) =
        (p - 1) * (log (P V) - log (G V)) + log (P V) by ring,exp_add,exp_log hv]
    rw [← he]
    ring
  simp [hV,truncatedTilt]

theorem PowerEnvelope.score_measurable (hP : PowerEnvelope l L P) (ha : HasWeakScore P A) :
    AEMeasurable A volume := by
  apply aemeasurable_pi_lambda
  intro i
  refine (hP.integrable.aemeasurable.inv.smul (ha.integrable i).aemeasurable).congr ?_
  filter_upwards [hP.pos] with V hv
  exact inv_smul_smul₀ hv.ne' _

theorem PowerEnvelope.tilt_dissipation (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L G) (hl : 0 < l) (hL : 0 < L) (hn : 0 < N)
    (hd : Integrable (dissipationDensity P A)) (B p : ℝ) :
    Integrable (dissipationDensity (truncatedTilt P G B p) A) := by
  have hn' : (N:ℝ) ≠ 0 := by positivity
  have hi : Integrable (fun V => collisionForm V (A V) * P V) := by
    simpa only [dissipationDensity,div_mul_cancel₀ _ hn'] using hd.mul_const (N:ℝ)
  exact (hP.tilt_weighted_integrable hG hl hL hi B p).div_const _

theorem PowerEnvelope.tilt_shifted_dissipation (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L G) (hl : 0 < l) (hL : 0 < L) (hn : 0 < N)
    (ha : HasWeakScore P A) (hd : Integrable (dissipationDensity P A))
    {U H : ℝ} (hf : FluxBounds f U H) (hz : 0 < truncatedPower P G B p) :
    Integrable (dissipationDensity (truncatedTilt P G B p) (p • shiftScore f A)) := by
  have hs : AEMeasurable (shiftScore f A) volume :=
    (hP.score_measurable ha).sub (aemeasurable_pi_lambda _ fun i =>
      (hf.diff.continuous.comp (continuous_apply i)).aemeasurable)
  have ht := tilt_integrable hz
  have hi : Integrable (dissipationDensity (truncatedTilt P G B p) (shiftScore f A)) := by
    refine (((hP.tilt_dissipation hG hl hL hn hd B p).const_mul 2).add
      ((ht.const_mul (2 * frozenConstant N B U H)).div_const (N:ℝ))).mono' ?_
      (hf.shiftScore_majorant (hP.tilt_nonneg hG hz) (tilt_support P G B p) A)
    exact (((measurable_collisionForm.comp_aemeasurable
      (aemeasurable_id.prodMk hs)).mul ht.aemeasurable).div_const _).aestronglyMeasurable
  refine (hi.const_mul (p ^ 2)).congr ?_
  filter_upwards with V
  simp only [dissipationDensity,Pi.smul_apply,ims_collisionForm_smul]
  ring

theorem ims_weighted_integrable {U : Configuration N → ℝ}
    (hi : Integrable (fun V => U V * truncatedTilt P G B p V)) (K : ℝ) :
    Integrable (fun V => U V * cutoffTilt P G K B p V) := by
  have hi' : Integrable (fun V => tiltRoot K V ^ 2 * (U V * truncatedTilt P G B p V)) := by
    refine hi.bdd_mul' ((tiltRoot_smooth K).continuous.pow 2).aestronglyMeasurable (c := 1) ?_
    filter_upwards with V
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (tiltRoot_range K V).2
  refine (hi'.div_const (tiltMass P G K B p)).congr ?_
  filter_upwards with V
  simp only [tiltMass,cutoffTilt,imsDensity,localizedDensity]
  ring

end FengWangKac.Sharp
