import FengWangKac.SharpTailResidual
import FengWangKac.SharpSmoothError

/-!
# From the static defect bound to the power estimate

Apply the static inequality only to the smooth branch, then combine
the entropy cost of localization with the unconditional tail estimate.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P : Configuration N → ℝ} {l L U H a b B K p C : ℝ}
  {f : Velocity → ℝ} {A : Configuration N → Configuration N}

def StaticTiltBound (f : Velocity → ℝ) (N : ℕ) (K C : ℝ) : Prop :=
  ∀ (F : Configuration N → ℝ) (Y : Configuration N → Configuration N),
    EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
    HasWeakRelativeScore F f Y → Integrable (dissipationDensity F Y) →
    integratedFluxDefect F Y (collisionFlux f) (meanFlux f) ≤
      1 / 4 * dissipation F Y + C * (normalizedEntropy F (tensorDensity f) + 1 / N)

def tiltScale (a b U H C : ℝ) := 2 * C + 4 * tailErrorScale a b U H

theorem tiltScale_pos (hd : FluxBounds f U H) (hC : 0 < C) (a b : ℝ) :
    0 < tiltScale a b U H C :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by norm_num) (tailErrorScale_nonneg hd a b))

private theorem estimate_algebra {n m e E c D J : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hm' : m ≤ 1) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hE : 0 ≤ E) (he : m * (n * e) ≤ E + log 2)
    (hd : D ≤ 1 / 4 * J + C * (e + 1 / n)) :
    m * (n * D - n * J / 4) + c * (4 * exp (-2 * n)) ≤ (2 * C + 4 * c) * (E + 1) := by
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have h₁ : n * D - n * J / 4 ≤ C * (n * e + 1) := by
      refine (sub_le_sub (mul_le_mul_of_nonneg_left hd hn.le) (le_refl (n * J / 4))).trans_eq ?_
      field_simp
      ring
    have h₂ : m * (n * e + 1) ≤ 2 * (E + 1) := by
      linarith only [hm',he,hE,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h₁ hm.le).trans ?_
    rw [mul_left_comm,mul_comm 2 C,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ hC
  · rw [mul_comm 4 c,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((exp_le_one_iff.mpr (by linarith)).trans (le_add_of_nonneg_left hE)) (by norm_num)) hc

theorem Slice.tilt_estimate (d : Slice a b U H f) (hn : 0 < N)
    (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L (tensorDensity (N := N) f))
    (hl : 0 < l) (hL : 0 < L) (hp : 1 ≤ p) (hq : p ≤ powerMax l L)
    (hK : powerThreshold l L ≤ K) (hB : 2 * K ≤ B)
    (hs : HasWeakScore P A) (hi : Integrable (dissipationDensity P A))
    (hC : 0 ≤ C) (hd : StaticTiltBound f N (2*K) C) :
    tiltDefect P (tensorDensity f) (shiftScore f A) (productScore f) (meanRate f) B p ≤
      tiltCost P (tensorDensity f) (shiftScore f A) B p / 4 +
      tiltScale a b U H C * (totalEntropy (truncatedTilt P (tensorDensity f) B p)
        (tensorDensity f) + 1) := by
  have hK' := (powerThreshold_pos hl L).trans_le hK
  have hB' : K ≤ B := by linarith
  have ht := power_tail_bounds hl hL hP hG hn hp hq hK hB'
  have hm := hP.tiltMass_pos hG hl hL hn hp hq hK hB'
  have hF := hP.cutoffTilt_entropyPair hG hl hL ht.pos hm
  have hY := hP.cutoff_score hG hl hL hp hK' hn hB hs (d.regular.of_le (by simp))
    d.profile.pos d.flux.diff.continuous ht.pos hm
  have hj := hP.tiltCost_integrable hG hl hL hn hs hi d.flux ht.pos
  have hv := hd _ _ hF (cutoffTilt_support P (tensorDensity f) hK' hn B p) hY
    (cutoffTilt_dissipation f hj)
  have he := hP.cutoffTilt_cost hG hl hL hn ht.pos K
  rw [totalEntropy_eq hn (cutoffTilt _ _ _ _ _)] at he
  have hE : 0 ≤ totalEntropy (truncatedTilt P (tensorDensity f) B p) (tensorDensity f) := by
    rw [totalEntropy_eq hn]
    exact mul_nonneg (Nat.cast_nonneg _) (hP.tilt_entropyPair hG hl hL ht.pos).entropy_nonneg
  apply sub_le_iff_le_add'.mp
  exact (ht.defect_localize hP hG hn hK' hm d.profile d.lower d.upper d.regular d.flux
    hs hj hF hY).trans (estimate_algebra (by positivity) hm (hP.tiltMass_le hG ht.pos K)
      hC (tailErrorScale_nonneg d.flux a b) hE he hv)

end FengWangKac.Sharp
