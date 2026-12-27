import FengWangKac.BoltzmannSmallCorrection

/-! # Exact decomposition and control of the retained pair statistic -/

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

theorem linear_young (hn : 0 < n) (b s : ℝ) :
    |b*s| ≤ n*b^2 + linearSquare n s := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hp
  rw [linearSquare,mul_add,mul_inv_cancel_left₀ hp.ne',abs_mul]
  have he := sq_nonneg ((n:ℝ)*|b| - |s|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at he
  linarith only [he,sq_nonneg s,mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg b)]

theorem small_stat_eq (hn : 2 ≤ n) (hb : 0 < tailMean T p A) (μ : Measure α)
    (H : α × α → ℝ) (g : α → ℝ) (x : Fin n → α) :
    stat n (smallPair H g T) x =
      stat n (restored μ H g T) x +
      tailMean T p A * (∑ i, smallLinear μ H g T p A x (x i)) +
      (n:ℝ)/2 * grandMean μ H g T := by
  let m := fun i => smallMean μ H g T (x i) - grandMean μ H g T / 2
  have he : (fun i j => smallPair H g T (x i,x j)) =
      fun i j => restored μ H g T (x i,x j) + (m i + m j) := by
    funext i j
    dsimp [restored,m]
    ring
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (n:ℝ)-1 ≠ 0 := by linarith
  have hh (i) : tailMean T p A * smallLinear μ H g T p A x (x i) =
      m i - grandMean μ H g T / 2 := by
    rw [smallLinear,mul_div_cancel₀ _ hb.ne']
    unfold m
    ring
  rw [stat,stat,pairSum,he,pairs_add,pair_projection m,mul_add,
    inv_mul_cancel_left₀ hx,mul_sum]
  simp only [hh,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pairSum]
  ring

theorem MultKernel.small_stat (h : MultKernel μ g p A H) (hn : 2 ≤ n) (hT : 0 < T)
    (hb : (n:ℝ)*tailMean T p A ^ 2 = A^2) (x : Fin n → α) :
    |stat n (smallPair H g T) x| ≤ |stat n (restored μ H g T) x| +
      smallScore μ H g T p A x + 2*A^2 := by
  have ht := tailMean_pos hT (zero_lt_one.trans_le h.bound_one) p
  rw [small_stat_eq hn ht μ]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul ((n:ℝ)/2),abs_of_nonneg (by positivity : (0:ℝ) ≤ n/2)]
  have he := linear_young (by omega : 0 < n) (tailMean T p A)
    (∑ i, smallLinear μ H g T p A x (x i))
  unfold smallScore rowScore
  linarith only [he,hb,mul_le_mul_of_nonneg_left (h.grand_bound hT)
    (Nat.cast_nonneg (α := ℝ) n),sq_nonneg A]

end FengWangKac.Boltzmann.Sums
