import FengWangKac.KacDual
import FengWangKac.MollifiedScore
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Density of smooth tests for weighted particle laws

First approximate by compactly supported continuous functions for the
finite measure. Convolution is taken with respect to Lebesgue measure.
Absolute continuity transfers almost everywhere convergence back to the
weighted law, where a constant majorant is integrable.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {μ : Measure (Configuration N)} [IsFiniteMeasure μ]

theorem particleMollify_compact {g : Configuration N → ℝ} (hk : HasCompactSupport g) (n : ℕ) :
    HasCompactSupport (particleMollify n g) := by
  rw [particleMollify_eq_convolution]
  exact (particleBump_compact n).convolution _ hk

namespace KacDual

theorem mollify_tendsto_L1 (h : μ ≪ volume) {g : Configuration N → ℝ}
    (hc : Continuous g) (hk : HasCompactSupport g) :
    Tendsto (fun n => ∫ V, ‖g V - particleMollify n g V‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  have hi : Integrable g := hc.integrable_of_hasCompactSupport hk
  have ht := (particleMollify_ae_tendsto hi.locallyIntegrable).filter_mono h.ae_le
  rw [← integral_zero (Configuration N) ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => C + C) ?_
    (integrable_const _) ?_ ?_
  · intro n
    exact (hc.sub (particleMollify_smooth hi.locallyIntegrable n).continuous).norm.aestronglyMeasurable
  · intro n
    filter_upwards with V
    have hb : ‖particleMollify n g V‖ ≤ C := by
      rw [Real.norm_eq_abs, abs_le]
      refine particleMollify_bounds hi (ae_of_all _ fun W _ => ?_) n
      exact abs_le.mp (hC W)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hC V) hb)
  · filter_upwards [ht] with V hv
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x := g V)).sub hv).norm

/-- Smooth compact tests approximate any L¹ class in the weighted law. -/
theorem smooth_dense (h : μ ≪ volume) (f : Lp ℝ 1 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Configuration N → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∃ hg : Integrable g μ, dist f (hg.toL1 g) < ε := by
  obtain ⟨g,hk,he,hc,hi⟩ :=
    (L1.integrable_coeFn f).exists_hasCompactSupport_integral_sub_le (half_pos hε)
  obtain ⟨n,hn⟩ := ((mollify_tendsto_L1 h hc hk).eventually (gt_mem_nhds (half_pos hε))).exists
  have hs := particleMollify_smooth (hc.locallyIntegrable (μ := volume)) n
  have hm := particleMollify_compact hk n
  have hj : Integrable (particleMollify n g) μ := hs.continuous.integrable_of_hasCompactSupport hm
  refine ⟨particleMollify n g, hs, hm, hj, ?_⟩
  have h₁ : dist f (hi.toL1 g) ≤ ε / 2 := by
    rw [L1.dist_eq_integral_dist]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) he
    filter_upwards [hi.coeFn_toL1] with V hv
    rw [hv, dist_eq_norm]
  have h₂ : dist (hi.toL1 g) (hj.toL1 _) < ε / 2 := by
    rw [L1.dist_eq_integral_dist]
    refine lt_of_eq_of_lt (integral_congr_ae ?_) hn
    filter_upwards [hi.coeFn_toL1,hj.coeFn_toL1] with V hv hw
    rw [hv, hw, dist_eq_norm]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves ε))

/-- Weighted L¹ functionals can be identified using only smooth compact tests. -/
theorem ext_of_smooth (h : μ ≪ volume) {ℓ T : Lp ℝ 1 μ →L[ℝ] ℝ}
    (he : ∀ g : Configuration N → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ hg : Integrable g μ, ℓ (hg.toL1 g) = T (hg.toL1 g)) : ℓ = T := by
  apply ContinuousLinearMap.ext
  intro f
  have hf : f ∈ closure {g | ℓ g = T g} := by
    refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
    obtain ⟨g,hg,hk,hi,hd⟩ := smooth_dense h f hε
    exact ⟨hi.toL1 g, he g hg hk hi, hd⟩
  rwa [(isClosed_eq ℓ.continuous T.continuous).closure_eq] at hf

end KacDual
end FengWangKac
