import FengWangKac.KacGridFixed

/-! # Chaining adjacent increments at one level and across two levels -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

variable [PseudoMetricSpace E] {Z : ℝ → E}

theorem Edges.chain (h : Edges Z M n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ M * count n) :
    dist (Z (point n j)) (Z (point n i)) ≤ ((j:ℝ) - i) * tolerance n := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    refine (dist_triangle _ (Z (point n j)) _).trans ?_
    refine (add_le_add (h j hj) (ih (Nat.le_of_succ_le hj))).trans_eq ?_
    push_cast
    ring

theorem Edges.step (h : Edges Z M (n+1)) (ht : 0 ≤ t) (hm : t ≤ M) :
    dist (Z (lower (n+1) t)) (Z (lower n t)) ≤ 256 * tolerance (n+1) := by
  obtain ⟨ha,hb⟩ := index_refine n ht
  have he := h.chain ha (index_le (n+1) ht hm)
  rw [point_refine] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (tolerance_pos _).le)
  apply sub_le_iff_le_add'.mpr
  exact_mod_cast hb

theorem Edges.close_of_le (h : Edges Z M n) (hst : s ≤ t) (ht : 0 ≤ t)
    (hm : t ≤ M) (hd : t - s ≤ width n) :
    dist (Z (lower n t)) (Z (lower n s)) ≤ tolerance n := by
  refine (h.chain (index_mono n hst) (index_le n ht hm)).trans
    (mul_le_of_le_one_left (tolerance_pos _).le ?_)
  apply sub_le_iff_le_add'.mpr
  exact_mod_cast index_close ht hd

theorem Edges.close (h : Edges Z M n) (hs : s ∈ Icc (0:ℝ) M) (ht : t ∈ Icc (0:ℝ) M)
    (hd : dist t s ≤ width n) : dist (Z (lower n t)) (Z (lower n s)) ≤ tolerance n := by
  rw [Real.dist_eq] at hd
  rcases le_total s t with hst|hst
  · exact h.close_of_le hst ht.1 ht.2 ((le_abs_self _).trans hd)
  rw [dist_comm]
  rw [abs_sub_comm] at hd
  exact h.close_of_le hst hs.1 hs.2 ((le_abs_self _).trans hd)

end FengWangKac.KacProcess.Grid
