import FengWangKac.KacAngularEstimate
import FengWangKac.SmoothParticleComparison
import FengWangKac.KacDiagonalTimeSpatial
import FengWangKac.BoundedEntropyCoreBranch

/-!
# The weighted entropy drop for bounded particle solutions

The spatial estimates are applied at fixed particle number. They allow
a lower bound for the time integral of any admissible test of the smooth
dissipation. Taking the test to be zero gives entropy contraction.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac

open SmoothParticle IteratedIntegral

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {ψ : ℝ → ℝ}
  {a : InitialBounds} {f : Velocity → ℝ} {r t : ℝ}

/-- Propagate an arbitrary tested lower bound through both limits. -/
theorem UniqueWeakKacFrom.entropy_drop (hw : UniqueWeakKacFrom F) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (hf : InitialDensity a f) (hi : F 0 = tensorDensity f)
    (hcψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hr : 0 ≤ r) (hrt : r ≤ t) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume r t)
    (htest : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Tested (cost F ψ) (error N ψ) s (g s)) :
    (∫ s in r..t, g s) ≤ weightedEntropy ψ (F r) - weightedEntropy ψ (F t) := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := hw.gaussian hf hi
  have hcomp : Comparison (drop F ψ) (cost F ψ) (error N ψ) := by
    intro δ hδ
    obtain ⟨M,hM⟩ := angular_weighted_estimate hn hδ hcψ hk hb hC hc hD hd
    refine ⟨M,fun m => ?_⟩
    obtain ⟨E,B,hB,hE⟩ := hM m
    refine ⟨fun n s => E n (F s),B,?_,fun s hs => hE _ (hF.integrable hs) (he s hs)⟩
    filter_upwards [hB] with n hn' s hs
    obtain ⟨h₁,h₂⟩ := hn' _ (hF.integrable hs) (he s hs)
    exact ⟨h₁.2,h₂⟩
  have hlim (m : ℕ) := hF.roundEntropy_time hC hc hD hd he (localEntropyWeight_smooth hcψ m)
    (localEntropyWeight_compact hk m) (localEntropyWeight_distinct ψ m) hr hrt
  have hi' := hw.integrable_mul_log hf hi hF
  let b := fun m => (localEntropy (localEntropyWeight ψ m) (F r) -
    localEntropy (localEntropyWeight ψ m) (F t)) / N
  have hb' : Tendsto b atTop (𝓝 (weightedEntropy ψ (F r) - weightedEntropy ψ (F t))) := by
    simpa only [b,sub_div] using (KacDiagonal.endpoint_limit hcψ hb (hi' r hr)).sub
      (KacDiagonal.endpoint_limit hcψ hb (hi' t (hr.trans hrt)))
  rw [intervalIntegral.integral_of_le hrt]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt] at hg
  have hs : Ioc r t ⊆ Ioi 0 := fun _ h => hr.trans_lt h.1
  refine hcomp.integral (cutoffEnergy_limit hk) ?_ hg
    (ae_restrict_of_ae_restrict_of_subset hs htest) ?_ ?_ hb'
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    exact (hr.trans_lt hs'.1).le
  · intro m
    exact (hlim m).1.mono fun n hn' =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp hn'.1
  · intro m
    simpa only [drop,b,intervalIntegral.integral_of_le hrt] using (hlim m).2

/-- Contraction requires no global Fisher information or weak score. -/
theorem UniqueWeakKacFrom.entropy_contraction (hw : UniqueWeakKacFrom F) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (hf : InitialDensity a f) (hi : F 0 = tensorDensity f) :
    CompactEntropyContraction F := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := hw.gaussian hf hi
  intro ψ hψ hk hb r t hr hrt
  have ht : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Tested (cost F ψ) (error N ψ) s 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    exact tested_zero hb s (roundMollify_positive hC hc hD hd (hF.integrable hs'.le) (he s hs'.le))
  have h := hw.entropy_drop hn hF hf hi hψ hk hb hr hrt (g := fun _ => 0)
    intervalIntegrable_const ht
  simpa only [intervalIntegral.integral_zero,sub_nonneg] using h

end FengWangKac
