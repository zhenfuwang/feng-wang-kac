import FengWangKac.KacGridTelescope

/-! # Limits of lower grid approximations with a quantitative error -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

variable [MetricSpace E] [Nonempty E] [CompleteSpace E] {Z : ℝ → E}

def path (Z : ℝ → E) (t : ℝ) : E :=
  limUnder atTop (fun n => Z (lower n t))

theorem Regular.tendsto (h : Regular Z) (ht : 0 ≤ t) :
    Tendsto (fun n => Z (lower n t)) atTop (𝓝 (path Z t)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchy ht))

theorem Regular.approx (h : Regular Z) (he : ∀ j ≥ n, Edges Z M j)
    (ht : t ∈ Icc (0:ℝ) M) :
    dist (path Z t) (Z (lower n t)) ≤ 1024 * tolerance n := by
  apply le_of_tendsto ((h.tendsto ht.1).dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (telescope he ht hm).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (tolerance_pos m).le) (by norm_num))

theorem Regular.dist_le (h : Regular Z) (he : ∀ j ≥ n, Edges Z M j)
    (hs : s ∈ Icc (0:ℝ) M) (ht : t ∈ Icc (0:ℝ) M)
    (hd : dist t s ≤ width n) : dist (path Z t) (path Z s) ≤ 2049 * tolerance n := by
  refine (dist_triangle4 _ (Z (lower n t)) (Z (lower n s)) _).trans ?_
  rw [dist_comm (Z (lower n s)) (path Z s)]
  linarith only [h.approx he ht,h.approx he hs,(he n le_rfl).close hs ht hd]

end FengWangKac.KacProcess.Grid
