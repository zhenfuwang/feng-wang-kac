import FengWangKac.KacTestRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time regularity of particle observables

The integrated weak law gives continuity for each smooth compact test.
For tests supported away from all collision diagonals it also gives a
classical time derivative at every positive time.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace FengWangKac.IsWeakKacSolution

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {φ : Configuration N → ℝ}

theorem continuous_compact_test (hF : IsWeakKacSolution F)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun s => ∫ V, φ V * F s V) (Icc 0 T) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (hF.weak φ hφ hk T hT).2.1
  have hc := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi)
  apply ((continuousOn_const (c := ∫ V, φ V * F 0 V)).add hc).congr
  intro s hs
  simpa only [intervalIntegral.integral_of_le hs.1] using (hF.weak φ hφ hk s hs.1).2.2

theorem hasDerivAt_compact_test (hF : IsWeakKacSolution F)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : ∀ W ∈ tsupport φ, Function.Injective W) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ V, φ V * F s V) (∫ V, kacGenerator φ V * F t V) t := by
  have hc := (hF.continuous_compact_test (contDiff_kacGenerator hφ hs)
    (compact_kacGenerator hk) (show 0 ≤ t + 1 by linarith)).mono Ioo_subset_Icc_self
  have hmem : t ∈ Ioo 0 (t+1) := ⟨ht,by linarith⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.weak φ hφ hk t ht.le).2.1
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t hmem)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hmem))
  apply (hd.const_add (∫ V, φ V * F 0 V)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact (hF.weak φ hφ hk r (le_of_lt hr)).2.2

end FengWangKac.IsWeakKacSolution
