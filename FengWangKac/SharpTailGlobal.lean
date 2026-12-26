import FengWangKac.SharpTailCommon
import FengWangKac.SharpTailPath

/-!
# Uniform power moments and integrated collision loss

For a fixed finite time horizon, the exponent and bound are common
to both laws and all smoothing radii with N h² at most one.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

variable {l L U H T : ℝ}

theorem estimates_of_balance (hl : 0 < l) (hL : 0 < L)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ p > (1 : ℝ), ∃ M > (0 : ℝ), ∀ u, Reference l L U H u →
    ∀ {N : ℕ}, 0 < N → ∀ (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N),
    (F 0 =ᵐ[volume] tensorDensity (u 0) →
      PowerScores F A (min l 1) (envelopeCost l L) →
      (∀ B, 2 * powerThreshold (min l 1) (envelopeCost l L) ≤ B →
        PowerBalance F (fun t => tensorDensity (u t)) (fun t => shiftScore (u t) (A t))
          (fun t => productScore (u t)) (fun t => meanRate (u t)) B
          (powerMax (min l 1) (envelopeCost l L)) T) →
      GlobalPowerEstimate F (fun t => tensorDensity (u t))
        (fun t => shiftScore (u t) (A t)) T p M) ∧
    (∀ h : ℝ, 0 < h → h ≤ 1 → (N : ℝ) * h ^ 2 ≤ 1 →
      F 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
      PowerScores F A (smoothPowerLower l L) (smoothPowerUpper l L) →
      (∀ B, 2 * smoothThreshold l L ≤ B →
        PowerBalance F (fun t => tensorDensity (smooth h (u t)))
          (fun t => shiftScore (smooth h (u t)) (A t)) (fun t => productScore (smooth h (u t)))
          (fun t => smoothRate h (u t)) B (smoothMax l L) T) →
      GlobalPowerEstimate F (fun t => tensorDensity (smooth h (u t)))
        (fun t => shiftScore (smooth h (u t)) (A t)) T p M) := by
  obtain ⟨C,hC,hc⟩ := original_power_comparison hl hL hU hH
  obtain ⟨D,hD,hd⟩ := smooth_power_comparison hl hL hU hH
  have h₁ := lt_min hl zero_lt_one
  have h₂ := zero_lt_one.trans (envelopeCost_gt_one l hL)
  have h₃ := smoothPowerLower_pos hl L
  have h₄ := smoothPowerUpper_pos l hL
  let a := min (min l 1) (smoothPowerLower l L)
  let b := max (envelopeCost l L) (smoothPowerUpper l L)
  have ha : 0 < a := lt_min h₁ h₃
  have hb : 0 < b := h₂.trans_le (le_max_left _ _)
  have hE : 0 ≤ max C D := hC.le.trans (le_max_left _ _)
  refine ⟨_,(globalPower_mem ha hb hE hT).1,_,globalEstimateBound_pos a b (max C D) T,?_⟩
  intro u d N hn F A
  constructor
  · intro h₀ hA hbal
    have hf := d.profiles hn (hA.input T).law h₀ T
    have hK := powerThreshold_pos h₁ (envelopeCost l L)
    exact (hc u d hn F A h₀ hA T hT hbal).estimate hf h₁ h₂ hn (by linarith)
      (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) ha hb hE hT
  intro h hh hh' hN h₀ hA hbal
  have hf := d.smooth_profiles hh hh' hn (hA.input T).law h₀ T
  have hK := smoothThreshold_pos hl L
  exact (hd u d hn h hh hh' hN F A h₀ hA T hT hbal).estimate hf h₃ h₄ hn
    (by change smoothThreshold l L ≤ 2 * smoothThreshold l L; linarith)
    (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) ha hb hE hT

end FengWangKac.Sharp
