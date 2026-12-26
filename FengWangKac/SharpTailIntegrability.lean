import FengWangKac.SharpTailPointwise
import FengWangKac.SharpSmoothDivergence

/-!
# Integrability of the power defect under the tilt
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L U H a b B p : ℝ}
  {f : Velocity → ℝ} {A Y : Configuration N → Configuration N}

theorem meanRate_continuous (hb : FluxBounds f U H) (hc : ContDiff ℝ 1 (meanFlux f)) :
    Continuous (meanRate (N := N) f) := by
  have hd : Continuous (meanDefect f) :=
    (divergence_cont hc).add (hc.continuous.inner hb.diff.continuous)
  exact continuous_finset_sum _ fun i _ => hd.comp (continuous_apply i)

private theorem hform {Z : Configuration N → Configuration N} (hz : AEMeasurable Z volume) :
    AEMeasurable (fun V => collisionForm V (Z V)) volume := by
  have hx := (measurable_collisionForm (N := N)).comp_aemeasurable (aemeasurable_id.prodMk hz)
  exact hx

theorem mixed_measurable (ha : AEMeasurable A volume) (hy : AEMeasurable Y volume) :
    AEMeasurable (fun V => KacEntropyYoung.mixed V (A V) (Y V)) volume := by
  refine ((((hform (hy.add ha)).sub (hform hy)).sub (hform ha)).div_const (2:ℝ)).congr ?_
  filter_upwards with V
  have h := KacEntropyYoung.expand V (Y V) (A V) 1 1
  simp only [one_smul] at h
  rw [h]
  ring

theorem tilt_energy_integrable (hz : 0 < truncatedPower P G B p) :
    Integrable (fun V => (1 + energy V) ^ 2 * truncatedTilt P G B p V) :=
  integrable_mul_lowEnergy (tilt_integrable hz) (tilt_support P G B p)
    ((continuous_const.add continuous_energy).pow 2)

theorem PowerEnvelope.tiltDefect_integrable (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L G) (hn : 0 < N)
    (hf : GaussianProfile a b f) (ha : 0 < a) (hb : 0 < b)
    (hc : ContDiff ℝ (1+1) f) (hd : FluxBounds f U H)
    (hs : HasWeakScore P A) (hz : 0 < truncatedPower P G B p)
    (hi : Integrable (tiltCostDensity P G (shiftScore f A) B p)) :
    Integrable (fun V => powerDefect (shiftScore f A) (productScore f) (meanRate f) p V *
      truncatedTilt P G B p V) := by
  have hy : AEMeasurable (productScore (N := N) f) volume :=
    aemeasurable_pi_lambda _ fun i => (hd.diff.continuous.comp (continuous_apply i)).aemeasurable
  have hr : AEMeasurable (fun V => p • shiftScore f A V) volume :=
    aemeasurable_const.smul ((hP.score_measurable hs).sub hy)
  have hw := meanRate_continuous (N := N) hd (hf.meanFlux_regular ha hb hc hd)
  refine ((hi.div_const 4).add ((tilt_energy_integrable hz).const_mul
    (tailErrorScale a b U H))).mono' ?_ ?_
  · exact (((mixed_measurable hr hy).add hw.aemeasurable).neg.mul
      (tilt_integrable hz).aemeasurable).aestronglyMeasurable
  filter_upwards [hP.tilt_nonneg hG hz] with V hv
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
  refine (mul_le_mul_of_nonneg_right (powerDefect_abs hn hf ha hb hd _ _ _) hv).trans_eq ?_
  simp only [tiltCostDensity,Pi.add_apply]
  ring

end FengWangKac.Sharp
