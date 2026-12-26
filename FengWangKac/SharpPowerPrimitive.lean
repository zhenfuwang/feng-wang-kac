import FengWangKac.KacLocalPrimitive
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Integration of a compactly supported power derivative

The time derivative need only be measurable in space on the open time
interval. Measurability of the integrated rate follows from measurability
of the derivative, so no continuity in time of this rate is required.
-/

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {K : Set (Configuration N)} {r t : ℝ}

/-- Fundamental theorem of calculus for separately continuous compact
integrands. The derivative can have a bound depending on the compact set. -/
theorem compact_primitive (hK : IsCompact K) (hrt : r ≤ t)
    {X Y : ℝ → Configuration N → ℝ}
    (hx : ∀ s ∈ Icc r t, ContinuousOn (X s) K)
    (hy : ∀ s ∈ Ioo r t, AEStronglyMeasurable (Y s) (volume.restrict K))
    (hc : ∀ V ∈ K, ContinuousOn (fun s => X s V) (Icc r t))
    (hd : ∀ V ∈ K, ∀ s ∈ Ioo r t, HasDerivAt (fun u => X u V) (Y s V) s)
    {B D : ℝ}
    (hb : ∀ s ∈ Icc r t, ∀ V ∈ K, ‖X s V‖ ≤ B)
    (hm : ∀ s ∈ Ioo r t, ∀ V ∈ K, ‖Y s V‖ ≤ D) :
    IntervalIntegrable (fun s => ∫ V in K, Y s V) volume r t ∧
      (∫ s in r..t, ∫ V in K, Y s V) =
        (∫ V in K, X t V) - ∫ V in K, X r V := by
  have hu : ContinuousOn (fun s => ∫ V in K, X s V) (Icc r t) :=
    continuousOn_of_dominated
      (fun s hs => (hx s hs).aestronglyMeasurable hK.measurableSet)
      (fun s hs => (ae_restrict_mem hK.measurableSet).mono (hb s hs))
      (integrableOn_const hK.measure_ne_top) ((ae_restrict_mem hK.measurableSet).mono hc)
  have hv (s) (hs : s ∈ Ioo r t) :
      HasDerivAt (fun u => ∫ V in K, X u V) (∫ V in K, Y s V) s := by
    obtain ⟨ε,hε,hs'⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hs)
    have hs'' : s ∈ Icc r t := Ioo_subset_Icc_self hs
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict K) (F := X) (F' := Y) (bound := fun _ => D) hε ?_
      ((hx s hs'').integrableOn_compact hK)
      (hy s hs) ?_
      (integrableOn_const hK.measure_ne_top) ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv'
      exact (hx v (Ioo_subset_Icc_self hv')).aestronglyMeasurable hK.measurableSet
    · filter_upwards [ae_restrict_mem hK.measurableSet] with V hV v hv'
      exact hm v (hs' hv') V hV
    · filter_upwards [ae_restrict_mem hK.measurableSet] with V hV v hv'
      exact hd V hV v (hs' hv')
  have hi : IntervalIntegrable (fun s => ∫ V in K, Y s V) volume r t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt,integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (integrableOn_const (C := D * volume.real K)
      (measure_Ioo_lt_top (a := r) (b := t) (μ := volume)).ne).mono' ?_ ?_
    · refine (measurable_deriv (fun s => ∫ V in K, X s V)).aestronglyMeasurable.congr ?_
      exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hv s hs).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (hm _ hs)
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrt hu hv hi⟩

end FengWangKac.Sharp.PowerLocal
