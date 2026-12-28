import FengWangKac.KacGridLimit
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Pathwise continuity and measurability of the grid limit -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

variable [MetricSpace E] [Nonempty E] [CompleteSpace E] {Z : ℝ → E}

theorem Regular.continuous (h : Regular Z) : ContinuousOn (path Z) (Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (t+1)
  obtain ⟨n,hn,he⟩ := small hε h M
  refine ⟨width n,width_pos n,fun s hs hd => ?_⟩
  have hu := hd.trans_le (width_le n)
  rw [Real.dist_eq] at hu
  exact (h.dist_le he ⟨ht,by linarith⟩
    ⟨hs,by linarith [(abs_lt.mp hu).2]⟩ hd.le).trans_lt hn

theorem measurable_path [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℝ → Ω → E} (h : ∀ t, 0 ≤ t → Measurable (X t)) (t : ℝ) :
    Measurable (fun x => path (fun s => X s x) t) := by
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n => X (lower n t)) (fun n => (h _ (lower_nonneg n t)).stronglyMeasurable)).measurable

end FengWangKac.KacProcess.Grid
