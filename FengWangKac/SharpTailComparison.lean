import FengWangKac.SharpTailSmoothing
import FengWangKac.SharpPowerInitial
import FengWangKac.SharpPowerBalance
import FengWangKac.SharpPowerGlobal

/-!
# Tilted comparison along the smoothed flow
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

variable {N : ℕ} {P : ℝ → Configuration N → ℝ} {l L U H a b B K C h T : ℝ}
  {u : ℝ → Velocity → ℝ} {A : ℝ → Configuration N → Configuration N}

def smoothTiltDefect (P : ℝ → Configuration N → ℝ) (u : ℝ → Velocity → ℝ)
    (A : ℝ → Configuration N → Configuration N) (h B t p : ℝ) :=
  tiltDefect (P t) (tensorDensity (smooth h (u t))) (shiftScore (smooth h (u t)) (A t))
    (productScore (smooth h (u t))) (smoothRate h (u t)) B p

theorem PowerData.tilt_estimate (d : PowerData a b U H u) (hn : 0 < N)
    (hh : 0 < h) (hh' : h ≤ 1) (hN : (N:ℝ) * h ^ 2 ≤ 1)
    (hP : PowerProfiles P (fun t => tensorDensity (smooth h (u t))) l L T)
    (hl : 0 < l) (hL : 0 < L) (hK : powerThreshold l L ≤ K) (hB : 2 * K ≤ B)
    (hs : ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasWeakScore (P t) (A t) ∧
      Integrable (dissipationDensity (P t) (A t)))
    (hC : 0 ≤ C) (hd : ∀ t, 0 < t → StaticTiltBound (smooth h (u t)) N (2*K) C) :
    TiltEstimate P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) B (smoothTiltScale a b U H C)
      (powerMax l L) T (smoothTiltDefect P u A h B) := by
  unfold TiltEstimate
  filter_upwards [hs,ae_restrict_mem measurableSet_Ioc] with t ht h
  intro p hp
  have h' := Ioc_subset_Icc_self h
  exact ((d.slice t h.1).smooth_tilt_estimate hn hh hh' hN
    (hP.envelope t h') (hP.reference t h') hl hL hp.1.le hp.2 hK hB ht.1 ht.2 hC (hd t h.1)).2

theorem PowerData.power_comparison (d : PowerData a b U H u) (hn : 0 < N)
    (hh : 0 < h) (hh' : h ≤ 1) (hN : (N:ℝ) * h ^ 2 ≤ 1)
    (hP : PowerProfiles P (fun t => tensorDensity (smooth h (u t))) l L T)
    (hl : 0 < l) (hL : 0 < L) (hT : 0 ≤ T) (hK : powerThreshold l L ≤ K)
    (hs : ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasWeakScore (P t) (A t) ∧
      Integrable (dissipationDensity (P t) (A t)))
    (hC : 0 ≤ C) (hd : ∀ t, 0 < t → StaticTiltBound (smooth h (u t)) N (2*K) C)
    (hb : ∀ B, 2 * K ≤ B → PowerBalance P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) (fun t => productScore (smooth h (u t)))
      (fun t => smoothRate h (u t)) B (powerMax l L) T) :
    PowerComparison P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) (smoothTiltScale a b U H C)
      (2 * K) (powerMax l L) T := by
  intro B hB
  have hK' := (powerThreshold_pos hl L).trans_le hK
  exact ⟨smoothTiltDefect P u A h B,
    (hb B hB).chainRule hP hl hL hT hn (by linarith),
    d.tilt_estimate hn hh hh' hN hP hl hL hK hB hs hC hd⟩

theorem Reference.tilt_estimate (d : Reference a b U H u) (hn : 0 < N)
    (hh : 0 < h) (hh' : h ≤ 1) (hN : (N:ℝ) * h ^ 2 ≤ 1)
    (hP : PowerProfiles P (fun t => tensorDensity (smooth h (u t))) l L T)
    (hl : 0 < l) (hL : 0 < L) (hK : powerThreshold l L ≤ K) (hB : 2 * K ≤ B)
    (hs : ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasWeakScore (P t) (A t) ∧
      Integrable (dissipationDensity (P t) (A t)))
    (hC : 0 ≤ C) (hd : ∀ t, 0 < t → StaticTiltBound (smooth h (u t)) N (2*K) C) :
    TiltEstimate P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) B (smoothTiltScale a b U H C)
      (powerMax l L) T (smoothTiltDefect P u A h B) :=
  d.powerData.tilt_estimate hn hh hh' hN hP hl hL hK hB hs hC hd

theorem Reference.power_comparison (d : Reference a b U H u) (hn : 0 < N)
    (hh : 0 < h) (hh' : h ≤ 1) (hN : (N:ℝ) * h ^ 2 ≤ 1)
    (hP : PowerProfiles P (fun t => tensorDensity (smooth h (u t))) l L T)
    (hl : 0 < l) (hL : 0 < L) (hT : 0 ≤ T) (hK : powerThreshold l L ≤ K)
    (hs : ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasWeakScore (P t) (A t) ∧
      Integrable (dissipationDensity (P t) (A t)))
    (hC : 0 ≤ C) (hd : ∀ t, 0 < t → StaticTiltBound (smooth h (u t)) N (2*K) C)
    (hb : ∀ B, 2 * K ≤ B → PowerBalance P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) (fun t => productScore (smooth h (u t)))
      (fun t => smoothRate h (u t)) B (powerMax l L) T) :
    PowerComparison P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) (smoothTiltScale a b U H C)
      (2 * K) (powerMax l L) T :=
  d.powerData.power_comparison hn hh hh' hN hP hl hL hT hK hs hC hd hb

end FengWangKac.Sharp
