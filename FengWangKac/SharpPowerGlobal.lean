import FengWangKac.SharpPowerDynamics
import FengWangKac.SharpPowerLimit

/-!
# Global power comparison on a finite time interval

Only the tilted defect bound and the chain rule on compact energy
sublevels are used beyond the Gaussian profiles and initial agreement.
The exponent and constants are independent of the particle count,
the particular trajectories and the truncation thresholds.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {l L C K T : ℝ}
  {P G : ℝ → Configuration N → ℝ} {A : ℝ → Configuration N → Configuration N}

def globalPower (l L C T : ℝ) := fixedPower C (powerMax l L) T

def globalMomentBound (l L C T : ℝ) :=
  exp (powerLogBound C (powerMax l L * log 2) T)

def globalLossBound (l L C T : ℝ) :=
  globalMomentBound l L C T *
    powerDissipationBound C (powerMax l L * log 2) (powerMax l L) T

theorem globalPower_mem (hl : 0 < l) (hL : 0 < L) (hC : 0 ≤ C) (hT : 0 ≤ T) :
    globalPower l L C T ∈ Ioc 1 (powerMax l L) := by
  have hr := fixedPower_gap hC (powerMax_gt_one hl hL) (right_mem_Icc.mpr hT)
  exact ⟨hr.1,hr.2.2⟩

def PowerComparison (P G : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) (C K p₀ T : ℝ) : Prop :=
  ∀ B, K ≤ B → ∃ I, PowerChainRule P G A B p₀ T I ∧ TiltEstimate P G A B C p₀ T I

theorem PowerProfiles.global_estimate (h : PowerProfiles P G l L T)
    (hl : 0 < l) (hL : 0 < L) (hC : 0 ≤ C) (hT : 0 ≤ T) (hn : 0 < N)
    (hd : PowerComparison P G A C K (powerMax l L) T) :
    let r := globalPower l L C T
    let H := fun t => powerDensity (P t) (G t) r
    let D := fun t => powerLossDensity (P t) (G t) (A t) r
    (∀ t ∈ Icc 0 T, Integrable (H t) ∧ (∫ V, H t V) ≤ globalMomentBound l L C T) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), Integrable (D s)) ∧
      IntervalIntegrable (fun s => ∫ V, D s V) volume 0 T ∧
      (∫ s in (0:ℝ)..T, ∫ V, D s V) ≤ globalLossBound l L C T := by
  let r := globalPower l L C T
  let M := max K (powerThreshold l L)
  have hr : r ∈ Ioc 1 (powerMax l L) := globalPower_mem hl hL hC hT
  have hr' : r ∈ Icc 1 (powerMax l L) := Ioc_subset_Icc_self hr
  have hp := powerMax_gt_one hl hL
  have hp' : 0 ≤ powerMax l L := zero_le_one.trans hp.le
  have hlog : 0 ≤ powerMax l L * log 2 := mul_nonneg hp' (log_nonneg (by norm_num))
  have hm : powerThreshold l L ≤ M := le_max_right _ _
  constructor
  · intro t ht
    have hi := (h.envelope _ ht).power_integrable (h.reference _ ht) hl hL hn hr'.1 hr'.2
    refine ⟨hi,remove_power_cutoff (K := M) hn hi
      ((h.envelope _ ht).power_pos (h.reference _ ht) r |>.mono fun _ h => h.le) ?_⟩
    intro B hb
    obtain ⟨I,hc,hi⟩ := hd B ((le_max_left _ _).trans hb)
    have he := h.evolution hl hL hn hT (hm.trans hb) hc hi
    have hu := (he.weighted hC hlog hp (powerMax_le_two l L) hT).1 t ht
    change exp (log (truncatedPower (P t) (G t) B r)) ≤ globalMomentBound l L C T at hu
    rw [exp_log (h.positive hl hL hn (hm.trans hb) ht hr')] at hu
    exact hu

  refine remove_dissipation_cutoff (K := M) hn hT ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ht : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
    exact (h.envelope _ ht).powerLoss_nonneg (h.reference _ ht) (A s) r
  intro B hb
  obtain ⟨I,hc,hi⟩ := hd B ((le_max_left _ _).trans hb)
  have he := h.evolution hl hL hn hT (hm.trans hb) hc hi
  obtain ⟨_,hi',hu⟩ := he.weighted hC hlog hp (powerMax_le_two l L) hT
  have hz (s) (hs : s ∈ Icc 0 T) := h.positive hl hL hn (hm.trans hb) hs hr'
  have heq : EqOn (fun s => exp (log (truncatedPower (P s) (G s) B r)) *
      (tiltCost (P s) (G s) (A s) B r / 4))
      (fun s => ∫ V in lowEnergy B N, powerLossDensity (P s) (G s) (A s) r V)
      (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun s hs => (power_loss_eq (hz s hs) (A s)).symm
  refine ⟨?_,hi'.congr (heq.mono uIoc_subset_uIcc),?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,hc.spatial r hr] with s hs hsp
    exact power_loss_integrableOn (hz s (Ioc_subset_Icc_self hs)) hsp
  exact (intervalIntegral.integral_congr heq).symm.trans_le hu

end FengWangKac.Sharp
