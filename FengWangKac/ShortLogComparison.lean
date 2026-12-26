import FengWangKac.ShortLogEnds
import FengWangKac.ShortLogTest
import FengWangKac.ShortMiddle

/-!
# The three-part logarithmic comparison at short times

For a time interval of length 3s, use heat scale s across the entire
particle evolution. The two end pieces vary the reference time and the
heat scale while keeping the particle distribution fixed.
-/

noncomputable section
open MeasureTheory Real Filter

namespace FengWangKac.ShortLog

open ShortTail

theorem short_comparison {L : ℝ} (hL : 0 < L) :
    ∃ B > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ {N : ℕ}, 0 < N → ∀ {F : ℝ → Configuration N → ℝ}, IsWeakKacSolution F →
      F 0 = tensorDensity (u 0) → ∀ t, 0 < t → t ≤ 1/(64*π*L) →
      (∫ V, logTensor (u 0) V * branch L (F 0) V) ≤
        (∫ V, logTensor (u t) V * branch L (F t) V) +
          B*N*exp (-2*(N:ℝ)) := by
  have hT : 0 < 1/(64*π*L) := by positivity
  obtain ⟨A,hA,hends⟩ := particle_ends hL
  obtain ⟨c,hc,B,hB,hfixed⟩ := time_test hL hT
  obtain ⟨C,hC,hmove⟩ := ShortMiddle.middle hT hL hc hB
  refine ⟨2*A+C,by positivity,?_⟩
  intro a ha u hu N hn F hF h₀ t ht hsmall
  let s := t/3
  have hs : 0 < s := by unfold s; positivity
  have hst : 3*s = t := by unfold s; ring
  have h3 := hst.trans_le hsmall
  have hsT := le_trans (by linarith only [hs] : s ≤ 3*s) h3
  obtain ⟨hleft,hright⟩ := hends ha u hu hn hF h₀ s hs h3
  have hmid := hmove ha u hu hn hF (EventuallyEq.of_eq h₀) hs hsT
    (hfixed ha u hu hn hF h₀ hs hsT h3)
  rw [hst] at hmid hright
  linarith only [hleft,hmid,hright]

end FengWangKac.ShortLog
