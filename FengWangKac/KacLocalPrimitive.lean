import FengWangKac.KacTestTime
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Integration of a compactly supported local entropy derivative

Separate spatial and temporal continuity and compact bounds suffice.
The derivative is required only in the open time interval. In particular,
one endpoint may be the initial time of a weak solution.
-/

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology

namespace FengWangKac.KacBump

variable {N : ℕ} {K : Set (Configuration N)} {r t : ℝ}

/-- Fundamental theorem of calculus for separately continuous compact
integrands. The derivative can have a bound depending on the compact set. -/
theorem compact_primitive (hK : IsCompact K) (hrt : r ≤ t)
    {X Y : ℝ → Configuration N → ℝ}
    (hx : ∀ s ∈ Icc r t, ContinuousOn (X s) K)
    (hy : ∀ s ∈ Icc r t, ContinuousOn (Y s) K)
    (hc : ∀ V ∈ K, ContinuousOn (fun s => X s V) (Icc r t))
    (he : ∀ V ∈ K, ContinuousOn (fun s => Y s V) (Icc r t))
    (hd : ∀ V ∈ K, ∀ s ∈ Ioo r t, HasDerivAt (fun u => X u V) (Y s V) s)
    {B D : ℝ}
    (hb : ∀ s ∈ Icc r t, ∀ V ∈ K, ‖X s V‖ ≤ B)
    (hm : ∀ s ∈ Icc r t, ∀ V ∈ K, ‖Y s V‖ ≤ D) :
    IntervalIntegrable (fun s => ∫ V in K, Y s V) volume r t ∧
      (∫ s in r..t, ∫ V in K, Y s V) =
        (∫ V in K, X t V) - ∫ V in K, X r V := by
  have hu : ContinuousOn (fun s => ∫ V in K, X s V) (Icc r t) :=
    continuousOn_of_dominated
      (fun s hs => (hx s hs).aestronglyMeasurable hK.measurableSet)
      (fun s hs => (ae_restrict_mem hK.measurableSet).mono (hb s hs))
      (integrableOn_const hK.measure_ne_top) ((ae_restrict_mem hK.measurableSet).mono hc)
  have hv : ContinuousOn (fun s => ∫ V in K, Y s V) (Icc r t) :=
    continuousOn_of_dominated
      (fun s hs => (hy s hs).aestronglyMeasurable hK.measurableSet)
      (fun s hs => (ae_restrict_mem hK.measurableSet).mono (hm s hs))
      (integrableOn_const hK.measure_ne_top) ((ae_restrict_mem hK.measurableSet).mono he)
  have hi := hv.intervalIntegrable_of_Icc (μ := volume) hrt
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrt hu ?_ hi⟩
  intro s hs
  obtain ⟨ε,hε,hs'⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hs)
  have hs'' : s ∈ Icc r t := Ioo_subset_Icc_self hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := X) (F' := Y) (bound := fun _ => D) hε ?_
    ((hx s hs'').integrableOn_compact hK)
    ((hy s hs'').aestronglyMeasurable hK.measurableSet) ?_
    (integrableOn_const hK.measure_ne_top) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv'
    exact (hx v (Ioo_subset_Icc_self hv')).aestronglyMeasurable hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with V hV v hv'
    exact hm v (Ioo_subset_Icc_self (hs' hv')) V hV
  · filter_upwards [ae_restrict_mem hK.measurableSet] with V hV v hv'
    exact hd V hV v (hs' hv')

end FengWangKac.KacBump
