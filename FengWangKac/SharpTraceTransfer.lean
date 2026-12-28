import FengWangKac.SharpTraceDeviation
import FengWangKac.SharpSobolevPowers

/-! # First-marginal stability and entropy comparison without classical derivatives at time zero -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

theorem trace_transfer (l U G H : ℝ) {M : ℝ} (hp : 1 < p) (hp' : p ≤ 2) (hM : 0 < M) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ u, PowerData l U G H u →
      (∀ v, ContinuousOn (fun t => u t v) (Ici 0)) →
      ∀ {T : ℝ}, AllPowers u T p M →
      ∀ {n : ℕ} (hn : 1 ≤ n) {h : ℝ}, 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
      ∀ {F P : ℝ → Configuration n → ℝ}, IsWeakKacSolution F → IsWeakKacSolution P →
        F 0 =ᵐ[volume] tensorDensity (u 0) →
        P 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
        ∀ t ∈ Icc 0 T, TransferEstimate hn (F t) (P t) (u t) h A B C := by
  let D := traceCost l U G H
  have hD : 0 < D := traceCost_pos _ _ _ _
  obtain ⟨K,hK,hk⟩ := trace_deviation l U G H (show (1:ℝ) < 4 by norm_num)
  obtain ⟨J,hJ,hj⟩ := first_test (show 1 < (1+p)/2 by linarith) (by linarith)
  let A := stabilityFactor M K J
  have hA : 0 < A := by unfold A stabilityFactor; positivity
  have hr := transferPower_gt hp
  have hl' := cutoffSlope_pos hr
  have hd' := sub_pos.mpr hr
  refine ⟨A,hA,logPenalty p A D,by unfold logPenalty; positivity,
    tailPenalty p M D,by unfold tailPenalty; positivity,?_⟩
  intro u hu hc T ha n hn h hh hh' hN F P hF hP h₀ h₁ t ht
  obtain ⟨_,_,_,hX⟩ := (ha hn F hF).1 h₀
  obtain ⟨_,_,_,hY⟩ := (ha hn P hP).2 h hh hh' hN h₁
  have hf := (hu.profile t ht.1).toPositiveDensity
  have he := hu.smoothed hh hh' 1 one_pos
  have hg := (hu.averaged_profile hh hh' t ht.1).toPositiveDensity
  have hs := transfer_law hu.lower hu.upper hn (hu.profile 0 le_rfl) (hu.diff 0 le_rfl).continuous
    (hu.profile t ht.1) (hu.diff t ht.1).continuous hF h₀ ht.1
  have hs' := transfer_law he.lower he.upper hn (hu.averaged_profile hh hh' 0 le_rfl)
    (smooth_contDiff (hu.diff 0 le_rfl).continuous hh).continuous
    (hu.averaged_profile hh hh' t ht.1)
    (smooth_contDiff (hu.diff t ht.1).continuous hh).continuous hP h₁ ht.1
  obtain ⟨hgf,hfg⟩ := hu.renyi_pair hc hh hh' t ht.1
  have hx := (entropy_change_of_reference hn one_pos hf hg hfg.1 hs.pair).1
  obtain ⟨hz,hw⟩ := hk u hu hc hn hh hh' hN hF hP h₀ h₁ t ht.1
  have hv := stability_of_power hn hx hs'.pair hs.exchangeable hs'.exchangeable hg hs'.positive
    hM.le hJ.le (hY.moments t ht).1 (hY.moments t ht).2 hz hw
    (hj hn hs'.pair hs'.exchangeable hg)
  exact ⟨hv,transfer_first hn hp hA.le hD.le hh.le hh' hf hg hs.pair hs'.pair
    (hX.moments t ht).1 (hX.moments t ht).2 hfg hgf hv⟩

end FengWangKac.Sharp
