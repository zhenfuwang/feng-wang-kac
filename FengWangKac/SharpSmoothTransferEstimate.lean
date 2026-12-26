import FengWangKac.SharpSmoothTransferData
import FengWangKac.SharpSmoothFirstTest
import FengWangKac.SharpSmoothStabilityMixed
import FengWangKac.SharpSmoothTransfer

/-!
# Removing the smoothing in the first marginal

Both estimates in the transfer lemma hold uniformly up to time T.
Only the moment component of the global power estimate is used.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp

variable {l L p M : ℝ}

structure TransferEstimate {n : ℕ} (hn : 1 ≤ n)
    (F P : Configuration n → ℝ) (f : Velocity → ℝ) (h A B C : ℝ) : Prop where
  stability : let D := fun x => marginalDensity hn F x - marginalDensity hn P x
              let S := fun x => marginalDensity hn P x + tensorDensity (smooth h f) x
              Integrable (fun x => D x ^ 2 / S x) ∧ (∫ x, D x ^ 2 / S x) ≤ A * h^4
  transfer : firstEntropy hn F f ≤ 100 * firstEntropy hn P (smooth h f) +
    B * h^4 * (1 + log n) + C / (n:ℝ)^3

theorem transfer_estimate (hl : 0 < l) (hL : 0 < L) (G H : ℝ)
    (hp : 1 < p) (hp' : p ≤ 2) (hM : 0 < M) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ u, Reference l L G H u →
      ∀ {n : ℕ} (hn : 1 ≤ n) {h T : ℝ}, 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
      ∀ {F P : ℝ → Configuration n → ℝ} {X Y : ℝ → Configuration n → Configuration n},
        IsWeakKacSolution F → IsWeakKacSolution P →
        F 0 =ᵐ[volume] tensorDensity (u 0) →
        P 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
        GlobalPowerEstimate F (fun t => tensorDensity (u t)) X T p M →
        GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t))) Y T p M →
        ∀ t ∈ Icc 0 T, TransferEstimate hn (F t) (P t) (u t) h A B C := by
  obtain ⟨D,hD,hd⟩ := smooth_renyi hl hL G H
  obtain ⟨K,hK,hk⟩ := power_z hl hL G H (show (1:ℝ) < 4 by norm_num)
  obtain ⟨J,hJ,hj⟩ := first_test (show 1 < (1+p)/2 by linarith) (by linarith)
  let A := stabilityFactor M K J
  have hA : 0 < A := by unfold A stabilityFactor; positivity
  have hr := transferPower_gt hp
  have hl' := cutoffSlope_pos hr
  have hd' := sub_pos.mpr hr
  refine ⟨A,hA,logPenalty p A D,by unfold logPenalty; positivity,
    tailPenalty p M D,by unfold tailPenalty; positivity,?_⟩
  intro u hu n hn h T hh hh' hN F P X Y hF hP h₀ h₁ hX hY t ht
  have hf := (hu.profile t ht.1).toPositiveDensity
  have d := hu.smoothed hh hh' 0 le_rfl
  have e := hu.smoothed hh hh' t ht.1
  have hg := e.profile.toPositiveDensity
  have hs := transfer_law hl hL hn (hu.profile 0 le_rfl) (hu.diff 0 le_rfl).continuous
    (hu.profile t ht.1) (hu.diff t ht.1).continuous hF h₀ ht.1
  have hs' := transfer_law d.lower d.upper hn d.profile d.diff.continuous
    e.profile e.diff.continuous hP h₁ ht.1
  obtain ⟨hgf,hfg⟩ := hd (hu.profile t ht.1) (hu.diff t ht.1) (hu.flux t ht.1) hh hh'
  have hx := (entropy_change_of_reference hn one_pos hf hg hfg.1 hs.pair).1
  obtain ⟨hz,hw⟩ := hk hn (hu.profile 0 le_rfl) (hu.diff 0 le_rfl) (hu.flux 0 le_rfl)
    hh hh' hN hF hP h₀ h₁ t ht.1
  have hv := stability_of_power hn hx hs'.pair hs.exchangeable hs'.exchangeable hg hs'.positive
    hM.le hJ.le (hY.moments t ht).1 (hY.moments t ht).2 hz hw
    (hj hn hs'.pair hs'.exchangeable hg)
  exact ⟨hv,transfer_first hn hp hA.le hD.le hh.le hh' hf hg hs.pair hs'.pair
    (hX.moments t ht).1 (hX.moments t ht).2 hfg hgf hv⟩

end FengWangKac.Sharp
