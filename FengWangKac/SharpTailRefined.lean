import FengWangKac.SharpTailLaw

/-!
# A common power strictly between one and two

The compact balance law and both tilted estimates apply to the weak
solutions themselves. The constants apply to every permitted smoothing
radius, including the one chosen after fixing the common exponent.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

variable {l L U H T : ℝ}

def AllPowers (u : ℝ → Velocity → ℝ) (T p M : ℝ) : Prop :=
  ∀ {N : ℕ}, 0 < N → ∀ F : ℝ → Configuration N → ℝ, IsWeakKacSolution F →
    (F 0 =ᵐ[volume] tensorDensity (u 0) →
      ∃ A, (∀ᵐ t ∂volume.restrict (Ioc 0 T), HasWeakScore (F t) (A t)) ∧
        WeightedKacEntropyLaw F A ∧
        GlobalPowerEstimate F (fun t => tensorDensity (u t))
          (fun t => shiftScore (u t) (A t)) T p M) ∧
    (∀ h : ℝ, 0 < h → h ≤ 1 → (N : ℝ) * h ^ 2 ≤ 1 →
      F 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
      ∃ A, (∀ᵐ t ∂volume.restrict (Ioc 0 T), HasWeakScore (F t) (A t)) ∧
        WeightedKacEntropyLaw F A ∧
        GlobalPowerEstimate F (fun t => tensorDensity (smooth h (u t)))
          (fun t => shiftScore (smooth h (u t)) (A t)) T p M)

theorem all_powers_positive (hl : 0 < l) (hL : 0 < L) (hU : 0 ≤ U) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ p ∈ Ioo (1:ℝ) 2, ∃ M > (0 : ℝ), ∀ u, PowerData l L U H u →
    (∀ v, ContinuousOn (fun t => u t v) (Ici 0)) →
    ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → AllPowers u T p M := by
  obtain ⟨C,hC,hc⟩ := original_power_comparison_positive hl hL hU hH
  obtain ⟨D,hD,hd⟩ := smooth_power_comparison_positive hl hL hU hH
  have h₁ := lt_min hl zero_lt_one
  have h₂ := zero_lt_one.trans (envelopeCost_gt_one l hL)
  have h₃ := smoothPowerLower_pos hl L
  have h₄ := smoothPowerUpper_pos l hL
  let a := min (min l 1) (smoothPowerLower l L)
  let b := max (envelopeCost l L) (smoothPowerUpper l L)
  have ha : 0 < a := lt_min h₁ h₃
  have hb : 0 < b := h₂.trans_le (le_max_left _ _)
  have hE : 0 ≤ max C D := hC.le.trans (le_max_left _ _)
  have hup : globalPower a b (max C D) T < 2 := by
    have hm := (movingPower_le hE (powerMax_gt_one ha hb) hT).trans (powerMax_le_two _ _)
    unfold globalPower fixedPower
    linarith
  refine ⟨_,⟨(globalPower_mem ha hb hE hT).1,hup⟩,_,globalEstimateBound_pos a b (max C D) T,?_⟩
  intro u d ht hs N hn F hF
  constructor
  · intro h₀
    obtain ⟨A,hA⟩ := d.scores hn hF h₀
    refine ⟨A,(hA.spatial T).mono fun _ x => x.1,hA.entropy,?_⟩
    have hf := d.profiles hn hF h₀ T
    have hK := powerThreshold_pos h₁ (envelopeCost l L)
    have hbal := d.balance ht hs hn hT hA
    exact (hc u d hn F A h₀ hA T hT (fun B _ => hbal B)).estimate hf h₁ h₂ hn (by linarith)
      (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) ha hb hE hT
  intro h hh hh' hN h₀
  obtain ⟨A,hA⟩ := d.smooth_scores hh hh' hn hF h₀
  refine ⟨A,(hA.spatial T).mono fun _ x => x.1,hA.entropy,?_⟩
  have hf := d.smooth_profiles hh hh' hn hF h₀ T
  have hK := smoothThreshold_pos hl L
  have hbal := d.smooth_balance ht hh hh' hn hT hA
  exact (hd u d hn h hh hh' hN F A h₀ hA T hT (fun B _ => hbal B)).estimate hf h₃ h₄ hn
    (by change smoothThreshold l L ≤ 2 * smoothThreshold l L; linarith)
    (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) ha hb hE hT

theorem all_powers (hl : 0 < l) (hL : 0 < L) (hU : 0 ≤ U) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ p ∈ Ioo (1:ℝ) 2, ∃ M > (0 : ℝ), ∀ u, Reference l L U H u →
    (∀ v, ContinuousOn (fun t => u t v) (Ici 0)) →
    ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → AllPowers u T p M := by
  obtain ⟨p,hp,M,hM,h⟩ := all_powers_positive hl hL hU hH hT
  exact ⟨p,hp,M,hM,fun u d => h u d.powerData⟩

end FengWangKac.Sharp
