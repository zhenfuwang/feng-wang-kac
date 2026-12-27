import FengWangKac.BoltzmannCoarseStatistic

/-! # The retained part of the multiplicative entropy estimate -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}
open InformationTheory

def smallCost (p A D : ℝ) :=
  quadraticCost A D + linearCost A D + 2*A^2 + 2*tailConstant p

theorem stat_abs_meas (hm : Measurable H) (n N : ℕ) :
    Measurable (fun x : Fin n → α => |stat N H x|) := by
  unfold stat pairSum
  simp_rw [← sum_edges]
  fun_prop

theorem MultKernel.small_cost (h : MultKernel μ g p A H) (hn : 2 ≤ n)
    (hk : klDiv ν (law μ n) ≠ ∞) (hj : Joint ν g p A) :
    Expected ν (fun x => |stat n (smallPair H g (powerLevel n p)) x|)
      (smallCost p A (klDiv ν (law μ n)).toReal) := by
  let T := powerLevel n p
  have hn' : 0 < n := by omega
  have hT := powerLevel_pos hn' p
  obtain ⟨_,hb,he⟩ := tailMean_level h.power (zero_lt_one.trans_le h.bound_one) hn'
  have hq := h.quadratic_gibbs hn hk (h.restored_centered T) (h.restored_bound hT hb)
  have hl := (h.small_linear hT hb n).entropy h.toPowerWeight hn' hk
  have hr := (hj.rare_cost h.toPowerWeight hn').scale zero_le_two
  have hu := ((hq.add hl).add (Expected.const ν (2*A^2))).add hr
  refine hu.mono (stat_abs_meas (h.smallPair_meas T) n n) (fun _ => abs_nonneg _) ?_
  intro x
  by_cases hx : x ∈ region g T A univ
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    exact (h.small_stat hn hT he x).trans
      (le_add_of_nonneg_right (mul_nonneg zero_le_two (rareCost_nonneg _ _ _ _)))
  rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,rareCost,
    Set.indicator_of_mem (Set.mem_compl hx),mul_one]
  exact (h.small_coarse hn hT (powerLevel_le h.power hn') x).trans (le_add_of_nonneg_left
    (by positivity))

end FengWangKac.Boltzmann.Sums
