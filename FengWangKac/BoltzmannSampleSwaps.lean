import FengWangKac.BoltzmannSamplePool

/-! # A positive tail estimate from the conditional sign bound -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Sample
open Sums Sharp Sharp.Rosenthal Sharp.Ghost

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}


def overflow (H : α × α → ℝ) (X : Fin n → α) :=
  max (squares H X - 32*(n:ℝ)^2) 0

def residual (H : α × α → ℝ) (Z : Copies n α) :=
  avg (fun m => overflow H (mix m Z.1 Z.2))

def signCost (s : ℝ) := 512 * exp (-s) * (2 * exp (1/2))

theorem residual_nonneg (H : α × α → ℝ) (Z : Copies n α) : 0 ≤ residual H Z := by
  rw [← avg_const n 0]
  exact avg_mono (fun _ => le_max_right _ _)

theorem card_bound (n : ℕ) : ((edges n).card : ℝ) ≤ (n:ℝ)^2 := by
  have hb : (edges n).card ≤ n*n := by simpa using (card_le_univ (edges n))
  rw [sq]
  exact_mod_cast hb

theorem direct (hs : ∀ x y, H (x,y) = H (y,x)) (hn : 2 ≤ n) (Z : Copies n α)
    (m : Mask n) :
    |doubleStat n H (Sharp.Ghost.exchange m Z)| ≤ (n:ℝ)^2 + pool H Z / 2 := by
  have hδ (i j : Fin n) : |delta H (Sharp.Ghost.exchange m Z) i j| ≤
      1 + poolEntry H Z i j := by
    rw [delta_swap,abs_mul,abs_mul]
    have hsg (i : Fin n) : |sign i m| = 1 := by unfold sign; split <;> norm_num
    rw [hsg,hsg,mul_one,mul_one]
    have hh := delta_sq H Z i j
    nlinarith only [hh,sq_abs (delta H Z i j),sq_nonneg (|delta H Z i j| - 2)]
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ)-1 := by linarith
  rw [doubleStat,abs_mul,abs_of_pos (inv_pos.mpr hn₀),← sum_edges]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by linarith :
    (1:ℝ) ≤ (n:ℝ)-1))).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun e _ => hδ e.1 e.2)).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_edges,pool_pairs hs,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact add_le_add (card_bound n) le_rfl

theorem large_pool (hs : ∀ x y, H (x,y) = H (y,x)) (hn : 2 ≤ n) (Z : Copies n α)
    (hp : 512*(n:ℝ)^2 < pool H Z) (m : Mask n) :
    |doubleStat n H (Sharp.Ghost.exchange m Z)| ≤ 16 * residual H Z := by
  have h : avg (fun m => squares H (mix m Z.1 Z.2)) ≤ residual H Z + 32*(n:ℝ)^2 := by
    rw [residual,← avg_const n (32*(n:ℝ)^2),← avg_add]
    exact avg_mono fun _ => sub_le_iff_le_add.mp (le_max_left _ _)
  linarith only [direct hs hn Z m,hp,h,pool_eq hs Z,sq_nonneg (n:ℝ)]

theorem tilt (x s : ℝ) :
    max (x - 512*s) 0 ≤ 512 * exp (-s) * exp (1/512 * x) := by
  rw [mul_assoc,← exp_add]
  exact max_le (by linarith only [add_one_le_exp (-s + 1/512*x)]) (by positivity)

theorem swaps (hs : ∀ x y, H (x,y) = H (y,x)) (hn : 2 ≤ n)
    (Z : Copies n α) (ht : 0 ≤ s) :
    avg (fun m => max (|doubleStat n H (Sharp.Ghost.exchange m Z)| - 512*s) 0) ≤
      signCost s + 16 * residual H Z := by
  by_cases hp : pool H Z ≤ 512 * (n:ℝ)^2
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (residual_nonneg H Z))
    refine (avg_mono (fun m => tilt _ s)).trans ?_
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left
      (pool_swap Z hn (by norm_num) hp (by norm_num)) (by positivity)
  refine le_add_of_nonneg_of_le (by unfold signCost; positivity) (avg_le fun m => ?_)
  exact max_le ((sub_le_self _ (by positivity)).trans (large_pool hs hn Z (lt_of_not_ge hp) m))
    (mul_nonneg (by norm_num) (residual_nonneg H Z))

end Continuation.Fluctuation.Restart.Sample
end FengWangKac.Boltzmann
