import FengWangKac.SharpBorelBlocks
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Exact preservation of every marginal entropy under sampling -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

theorem integral_transport {h : G → ℝ} (hg : MeasurePreserving g μ ν)
    (hh : Measurable h) : (∫ x, h (g x) ∂μ) = ∫ y, h y ∂ν := by
  rw [← hg.map_eq,integral_map hg.measurable.aemeasurable hh.aestronglyMeasurable]

variable [IsProbabilityMeasure μ] {R : Block G n → ℝ}

theorem marginal_transport (hg : MeasurePreserving g μ ν) (hr : Measurable R)
    (hk : k ≤ n) (x : Block E k) :
    marginal μ hk (R ∘ sample g n) x = marginal ν hk R (sample g k x) := by
  have hm : Measurable (append hk (sample g k x)) :=
    (append_measurable hk).comp (measurable_const.prodMk measurable_id)
  simp only [marginal,Function.comp_apply,sample_append]
  exact integral_transport (product_transport hg _) (hr.comp hm)

theorem entropy_transport [IsProbabilityMeasure ν] (hg : MeasurePreserving g μ ν)
    (hr : Measurable R) (hk : k ≤ n) :
    entropy μ hk (R ∘ sample g n) = entropy ν hk R := by
  simp only [entropy,marginal_transport hg hr hk]
  exact integral_transport (product_transport hg _)
    (Real.continuous_mul_log.measurable.comp (marginal_measurable hr hk))

end FengWangKac.Sharp.Borel
