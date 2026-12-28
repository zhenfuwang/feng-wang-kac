import FengWangKac.SharpTailProfiles
import FengWangKac.SharpStatic

/-!
# Uniform constants in the tilted inequalities

All constants are selected before the number of particles, the
smoothing radius and the two trajectories.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

variable {l L U H : ℝ}

def smoothThreshold (l L : ℝ) :=
  powerThreshold (smoothPowerLower l L) (smoothPowerUpper l L)

def smoothMax (l L : ℝ) :=
  powerMax (smoothPowerLower l L) (smoothPowerUpper l L)

theorem smoothThreshold_pos (hl : 0 < l) (L : ℝ) : 0 < smoothThreshold l L :=
  powerThreshold_pos (smoothPowerLower_pos hl L) _

theorem smoothMax_gt_one (hl : 0 < l) (hL : 0 < L) : 1 < smoothMax l L :=
  powerMax_gt_one (smoothPowerLower_pos hl L) (smoothPowerUpper_pos l hL)

theorem smooth_power_comparison_positive (hl : 0 < l) (hL : 0 < L) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ C > (0 : ℝ), ∀ u, PowerData l L U H u →
    ∀ {N : ℕ}, 0 < N → ∀ h : ℝ, 0 < h → h ≤ 1 → (N : ℝ) * h ^ 2 ≤ 1 →
    ∀ (F : ℝ → Configuration N → ℝ) (A : ℝ → Configuration N → Configuration N),
      F 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
      PowerScores F A (smoothPowerLower l L) (smoothPowerUpper l L) →
    ∀ T : ℝ, 0 ≤ T →
    (∀ B, 2 * smoothThreshold l L ≤ B →
      PowerBalance F (fun t => tensorDensity (smooth h (u t)))
        (fun t => shiftScore (smooth h (u t)) (A t)) (fun t => productScore (smooth h (u t)))
        (fun t => smoothRate h (u t)) B (smoothMax l L) T) →
    PowerComparison F (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) C (2 * smoothThreshold l L)
      (smoothMax l L) T := by
  have hK := smoothThreshold_pos hl L
  obtain ⟨C,hC,hs⟩ := static_tilt (2 * U) (curvatureScale U H) (2 * smoothThreshold l L)
    (lowerScale l L) (upperScale l L) (by positivity) (by unfold lowerScale; positivity)
    (by unfold upperScale; positivity)
  refine ⟨smoothTiltScale l L U H C,?_,?_⟩
  · have herror := errorMomentScale_nonneg l L U H hL
    unfold smoothTiltScale tiltScale tailErrorScale meanDefectScale curvatureScale
    positivity
  intro u d N hn h hh hh' hN F A h₀ hA T hT hb
  have hp := d.smooth_profiles hh hh' hn (hA.input T).law h₀ T
  refine d.power_comparison hn hh hh' hN hp (smoothPowerLower_pos hl L)
    (smoothPowerUpper_pos l hL) hT le_rfl (hA.spatial T) hC.le ?_ hb
  intro t ht
  have r := d.smoothed hh hh' t ht
  exact hs hn _ r.profile r.regular r.flux

theorem original_power_comparison_positive (hl : 0 < l) (hL : 0 < L) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    let K := powerThreshold (min l 1) (envelopeCost l L)
    let p₀ := powerMax (min l 1) (envelopeCost l L)
    ∃ C > (0 : ℝ), ∀ u, PowerData l L U H u →
    ∀ {N : ℕ}, 0 < N →
    ∀ (F : ℝ → Configuration N → ℝ) (A : ℝ → Configuration N → Configuration N),
      F 0 =ᵐ[volume] tensorDensity (u 0) →
      PowerScores F A (min l 1) (envelopeCost l L) →
    ∀ T : ℝ, 0 ≤ T →
    (∀ B, 2 * K ≤ B → PowerBalance F (fun t => tensorDensity (u t))
      (fun t => shiftScore (u t) (A t)) (fun t => productScore (u t))
      (fun t => meanRate (u t)) B p₀ T) →
    PowerComparison F (fun t => tensorDensity (u t))
      (fun t => shiftScore (u t) (A t)) C (2 * K) p₀ T := by
  intro K p₀
  have ha := lt_min hl zero_lt_one
  have hb := zero_lt_one.trans (envelopeCost_gt_one l hL)
  have hK : 0 < K := powerThreshold_pos ha _
  obtain ⟨C,hC,hs⟩ := static_tilt U H (2 * K) l L (by positivity) hl hL
  refine ⟨tiltScale l L U H C,?_,?_⟩
  · unfold tiltScale tailErrorScale meanDefectScale
    positivity
  intro u d N hn F A h₀ hA T hT hbal B hB
  have hp := d.profiles hn (hA.input T).law h₀ T
  have hB' : K ≤ B := by linarith
  refine ⟨_,(hbal B hB).chainRule hp ha hb hT hn hB',?_⟩
  unfold TiltEstimate
  filter_upwards [hA.spatial T,ae_restrict_mem measurableSet_Ioc] with t ht h
  intro p hq
  have r := d.slice t h.1
  have h' := Ioc_subset_Icc_self h
  exact r.tilt_estimate hn (hp.envelope t h') (hp.reference t h') ha hb hq.1.le hq.2 le_rfl
    hB ht.1 ht.2 hC.le (hs hn _ r.profile r.regular r.flux)

theorem smooth_power_comparison (hl : 0 < l) (hL : 0 < L) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ C > (0 : ℝ), ∀ u, Reference l L U H u →
    ∀ {N : ℕ}, 0 < N → ∀ h : ℝ, 0 < h → h ≤ 1 → (N : ℝ) * h ^ 2 ≤ 1 →
    ∀ (F : ℝ → Configuration N → ℝ) (A : ℝ → Configuration N → Configuration N),
      F 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
      PowerScores F A (smoothPowerLower l L) (smoothPowerUpper l L) →
    ∀ T : ℝ, 0 ≤ T →
    (∀ B, 2 * smoothThreshold l L ≤ B →
      PowerBalance F (fun t => tensorDensity (smooth h (u t)))
        (fun t => shiftScore (smooth h (u t)) (A t)) (fun t => productScore (smooth h (u t)))
        (fun t => smoothRate h (u t)) B (smoothMax l L) T) →
    PowerComparison F (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) C (2 * smoothThreshold l L)
      (smoothMax l L) T := by
  obtain ⟨C,hC,h⟩ := smooth_power_comparison_positive hl hL hU hH
  exact ⟨C,hC,fun u d {_} => h u d.powerData⟩

theorem original_power_comparison (hl : 0 < l) (hL : 0 < L) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    let K := powerThreshold (min l 1) (envelopeCost l L)
    let p₀ := powerMax (min l 1) (envelopeCost l L)
    ∃ C > (0 : ℝ), ∀ u, Reference l L U H u →
    ∀ {N : ℕ}, 0 < N →
    ∀ (F : ℝ → Configuration N → ℝ) (A : ℝ → Configuration N → Configuration N),
      F 0 =ᵐ[volume] tensorDensity (u 0) →
      PowerScores F A (min l 1) (envelopeCost l L) →
    ∀ T : ℝ, 0 ≤ T →
    (∀ B, 2 * K ≤ B → PowerBalance F (fun t => tensorDensity (u t))
      (fun t => shiftScore (u t) (A t)) (fun t => productScore (u t))
      (fun t => meanRate (u t)) B p₀ T) →
    PowerComparison F (fun t => tensorDensity (u t))
      (fun t => shiftScore (u t) (A t)) C (2 * K) p₀ T := by
  obtain ⟨C,hC,h⟩ := original_power_comparison_positive hl hL hU hH
  exact ⟨C,hC,fun u d {_} => h u d.powerData⟩

end FengWangKac.Sharp
