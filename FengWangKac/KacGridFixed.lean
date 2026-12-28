import FengWangKac.KacGridEdges

/-! # Recovery of a fixed-time observable along the grids -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

theorem fixed [IsFiniteMeasure Q] (h : FourthModulus Q Y) (ht : 0 ≤ t) :
    ∀ᵐ x ∂Q, Tendsto (fun n => Y (lower n t) x) atTop (𝓝 (Y t x)) := by
  obtain ⟨A,hA,hb⟩ := tail h
  have ha (n : ℕ) : Q.real (bad Y n (lower n t) t) ≤ A * (64/81 : ℝ)^n :=
    (hb n (lower_nonneg _ _) (lower_le n ht) (lower_error _ _).le).trans
      (mul_le_of_le_one_left (by positivity) (width_le _))
  filter_upwards [eventually_clear _ hA ha] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx,tolerance_zero.eventually (gt_mem_nhds hε)] with n hn he
  rw [dist_comm]
  exact (good_distance hn).trans_lt he

end FengWangKac.KacProcess.Grid
