import FengWangKac.SharpDualPairs

/-! # Pair counts for the first marginal identity -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


def scale (N : ℕ) := (↑(N-1):ℝ)/N

theorem sum_ordered (T : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, (T i j + T j i)) = ∑ i, ∑ j ∈ univ.erase i, T i j := by
  have he (i : Fin N) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  have hn (i : Fin N) : univ.erase i = univ.filter (fun j => i ≠ j) := by
    ext; simp [ne_comm]
  simp only [he,hn,sum_add_distrib,sum_filter]
  rw [sum_comm (f := fun i j => if i < j then T j i else 0), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt.mpr h.le,h.ne]
  · simp [h]
  · simp [h,not_lt.mpr h.le,h.ne']

theorem scaled_pairs (hn : 2 ≤ N) (T : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, (T i j + T j i)) / N = scale N * totalPairs T := by
  have hp : (↑(N-1):ℝ) ≠ 0 := by exact_mod_cast (show N-1 ≠ 0 by omega)
  rw [sum_ordered,scale,totalPairs,mul_comm,div_mul_div_comm,mul_comm (↑(N-1):ℝ)]
  simp [mul_div_mul_right _ _ hp]

theorem pairs_swap (T : Fin N → Fin N → ℝ) :
    totalPairs (fun i j => T j i) = totalPairs T := by
  rw [totalPairs,totalPairs,← sum_ordered,← sum_ordered]
  simp only [add_comm]

theorem pairs_add (T U : Fin N → Fin N → ℝ) :
    totalPairs (fun i j => T i j + U i j) = totalPairs T + totalPairs U := by
  simp only [totalPairs,sum_add_distrib,add_div]

theorem pairs_label (hn : 2 ≤ N) (b : Fin N → ℝ) :
    totalPairs (fun i _ => b i) = ∑ i, b i := by
  have hp : (↑(N-1):ℝ) ≠ 0 := by exact_mod_cast (show N-1 ≠ 0 by omega)
  simp only [totalPairs,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum]
  rw [mul_comm,mul_div_cancel_right₀ _ hp]

end FengWangKac.Sharp.Balance
