import FengWangKac.KacGridChain

/-! # Geometric error estimates and Cauchy convergence on each compact interval -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

variable [PseudoMetricSpace E] {Z : ℝ → E}

theorem telescope (he : ∀ j ≥ n, Edges Z M j)
    (ht : t ∈ Icc (0:ℝ) M) (hnm : n ≤ m) :
    dist (Z (lower m t)) (Z (lower n t)) ≤ 1024 * (tolerance n - tolerance m) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    refine (dist_triangle _ (Z (lower m t)) _).trans
      ((add_le_add ((he (m+1) (Nat.le_succ_of_le hm)).step ht.1 ht.2) ih).trans ?_)
    rw [tolerance_succ]
    linarith only [tolerance_pos m]

theorem small {ε : ℝ} (hε : 0 < ε) (h : Regular Z) (M : ℕ) :
    ∃ n, 2049 * tolerance n < ε ∧ ∀ j ≥ n, Edges Z M j := by
  have hd : Tendsto (fun n => 2049 * tolerance n) atTop (𝓝 0) := by
    simpa using tolerance_zero.const_mul (2049:ℝ)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h M)
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop m).and (hd.eventually (gt_mem_nhds hε))).exists
  exact ⟨n,he,fun j hj => hm j (hn.trans hj)⟩

theorem Regular.cauchy (h : Regular Z) (ht : 0 ≤ t) :
    CauchySeq (fun n => Z (lower n t)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt t
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨n,hn,he⟩ := small hε h M
  refine ⟨n,fun m hm => (telescope he ⟨ht,hM.le⟩ hm).trans_lt ?_⟩
  linarith only [hn,tolerance_pos m,tolerance_pos n]

end FengWangKac.KacProcess.Grid
